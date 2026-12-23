/-
Tests for limits of diagrams in ∞-categories.
-/
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.Witnesses.ThinSlice
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Models.NerveFiberSquare
import Canon.Models.NerveConeConverse
import Canon.Models.ConeOverPoint

/-!
# Tests for limits of diagrams in an ∞-category

* General facts: the notion is the limit cones in which the library's pullback squares are
  stated; every cone maps to a limit, two limits of one diagram map to each other; a limit of
  the empty diagram is a terminal object.
* The slice over the diagram: for a diagram of any shape in an ∞-category the limits are the final
  objects of the slice over the diagram, the ∞-category of cones that is formed with joins.
* Nerves of categories: for a functor `P` the limits of the nerve of `P` are exactly the cones
  that present limits of `P`, with the legs deciding already for a diagram of one object in a
  category with one object.  The cones over a cospan are the pullback cones of the category, the
  cone of a pullback is a limit, and a limit has the existence half of the universal property; in a
  thin category the limits of a cospan are exactly the pullbacks.  In a preorder they are the
  meets, with the cospan `3 ≤ 5 ≥ 4` of natural numbers as an example with non-limits.
  There the cone with apex `3` is a limit whose apex is not a terminal object: the legs matter.
* The ∞-category of spaces: over a constant diagram at the point, of any shape, the cones with
  apex the point are limits.
-/

namespace SSet

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialCategory NervePushout

section General

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- The cones over `p` are the vertices of the cone space of the library. -/
theorem coneOver_eq : ConeOver p = (coneSpace p) _⦋0⦌ :=
  rfl

/-- The notion is the limit cones `SSet.IsLimitCone` through which the pullback squares of the
library are defined. -/
theorem isLimitOfDiagram_iff_isLimitCone (c : (coneSpace p) _⦋0⦌) :
    IsLimitOfDiagram p c ↔ IsLimitCone c :=
  Iff.rfl

/-- A limit is a cone to which every cone maps contractibly: for every cone `w`, each sphere
`∂Δ[n] ⟶ Map(w, c)` in the mapping space of the cone space extends over the simplex `Δ[n]`. -/
theorem isLimitOfDiagram_iff_forall_boundary (c : (coneSpace p) _⦋0⦌) :
    IsLimitOfDiagram p c ↔ ∀ (w : (coneSpace p) _⦋0⦌) (n : ℕ)
      (s : (∂Δ[n] : SSet.{u}) ⟶ homSpace (coneSpace p) w c),
      ∃ d : Δ[n] ⟶ homSpace (coneSpace p) w c, ∂Δ[n].ι ≫ d = s :=
  forall_congr' fun _ => trivialFibrations_toUnit_iff_boundary _

/-- Every cone maps to a limit: there is an edge of the cone space from any cone to a limit. -/
theorem IsLimitOfDiagram.nonempty_edge {c : (coneSpace p) _⦋0⦌} (h : IsLimitOfDiagram p c)
    (w : (coneSpace p) _⦋0⦌) : Nonempty (Edge w c) := by
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (h w)
  exact nonempty_edge_of_homSpace _ _ _ v

/-- Two limits of one diagram map to each other in the cone space. -/
theorem IsLimitOfDiagram.nonempty_edge_and_nonempty_edge {c c' : (coneSpace p) _⦋0⦌}
    (h : IsLimitOfDiagram p c) (h' : IsLimitOfDiagram p c') :
    Nonempty (Edge c c') ∧ Nonempty (Edge c' c) :=
  ⟨h'.nonempty_edge c, h.nonempty_edge c'⟩

/-- A cone is its apex together with its legs: two cones over `p` with the same apex and the same
legs are equal. -/
theorem cone_ext_of_coneApex_of_coneLegs {c c' : (coneSpace p) _⦋0⦌}
    (ha : coneApex c = coneApex c') (hl : coneLegs c = coneLegs c') : c = c' := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hl
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ha

/-- Being a limit is a property of the pair of the apex and the legs of a cone: a cone with the
apex and the legs of a limit is that limit. -/
theorem IsLimitOfDiagram.of_coneApex_of_coneLegs {c c' : (coneSpace p) _⦋0⦌}
    (h : IsLimitOfDiagram p c) (ha : coneApex c = coneApex c') (hl : coneLegs c = coneLegs c') :
    IsLimitOfDiagram p c' :=
  cone_ext_of_coneApex_of_coneLegs ha hl ▸ h

/-- The legs of a cone form a natural transformation from the constant diagram at its apex to
the diagram: restricted to the end `0` of `Δ¹` they are the constant diagram at the apex, and
restricted to the end `1` they are the diagram `p`. -/
theorem coneLegs_evVertex (c : (coneSpace p) _⦋0⦌) :
    ((ihom K).map (X.evVertex 0)).app _ (coneLegs c) =
        (curry (snd K X ≫ X.toEHomStdSimplexZero)).app _ (coneApex c) ∧
      ((ihom K).map (X.evVertex 1)).app _ (coneLegs c) =
        diagramVertex (p ≫ X.toEHomStdSimplexZero) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
    (g := lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
      (const (diagramVertex (p ≫ X.toEHomStdSimplexZero))))) (Opposite.op ⦋0⦌)) c
  refine ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans ?_⟩
  exact const_app_vertex (Z := X) (diagramVertex (p ≫ X.toEHomStdSimplexZero)) (coneApex c)

/-- A limit of a diagram of empty shape is a terminal object: over an initial simplicial set a
cone is its apex, and it is a limit exactly when its apex is a terminal vertex of `X`. -/
theorem isLimitOfDiagram_iff_of_isInitial (hK : IsInitial K) (c : (coneSpace p) _⦋0⦌) :
    IsLimitOfDiagram p c ↔ IsHomTerminal X (coneApex c) :=
  isHomTerminal_coneSpace_iff_of_isInitial hK p c

/-- In the nerve of a preorder, a limit of the empty diagram is a greatest element. -/
theorem isLimitOfDiagram_nerve_iff_of_isInitial {P : Type u} [Preorder P] {p : K ⟶ nerve P}
    (hK : IsInitial K) (c : (coneSpace p) _⦋0⦌) :
    IsLimitOfDiagram p c ↔ ∀ b : P, b ≤ nerveEquiv (coneApex c) := by
  rw [isLimitOfDiagram_iff_of_isInitial hK]
  obtain ⟨a, ha⟩ : ∃ a : P, nerveEquiv.symm a = coneApex c := ⟨_, Equiv.symm_apply_apply _ _⟩
  rw [← ha, Equiv.apply_symm_apply]
  constructor
  · intro h b
    exact (trivialFibrations_toUnit_homSpace_nerve_iff b a).1 (h (nerveEquiv.symm b))
  · intro h w
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff b a).2 (h b)

/-- In the nerve of `0 < 1` the empty diagram has cones with apex `0` and with apex `1`, and a
cone is a limit exactly when its apex is `1`. -/
theorem isLimitOfDiagram_initial_nerve_fin_two_iff (p : ⊥_ SSet.{0} ⟶ nerve (Fin 2))
    (c : (coneSpace p) _⦋0⦌) :
    IsLimitOfDiagram p c ↔ coneApex c = nerveEquiv.symm 1 := by
  rw [isLimitOfDiagram_nerve_iff_of_isInitial initialIsInitial]
  constructor
  · intro h
    exact (Equiv.eq_symm_apply _).2 (le_antisymm (Fin.le_last _) (h 1))
  · intro h b
    rw [h, Equiv.apply_symm_apply]
    exact Fin.le_last b

/-- Both vertices of the nerve of `0 < 1` are apexes of cones over the empty diagram, so the
cone with apex `0` is a cone that is not a limit. -/
theorem exists_not_isLimitOfDiagram_initial_nerve_fin_two (p : ⊥_ SSet.{0} ⟶ nerve (Fin 2)) :
    (∃ c : (coneSpace p) _⦋0⦌, IsLimitOfDiagram p c) ∧
      ∃ c : (coneSpace p) _⦋0⦌, ¬ IsLimitOfDiagram p c := by
  obtain ⟨c₁, h₁⟩ := exists_coneApex_eq_of_isInitial initialIsInitial p (nerveEquiv.symm 1)
  obtain ⟨c₀, h₀⟩ := exists_coneApex_eq_of_isInitial initialIsInitial p (nerveEquiv.symm 0)
  refine ⟨⟨c₁, (isLimitOfDiagram_initial_nerve_fin_two_iff p c₁).2 h₁⟩, c₀, fun h => ?_⟩
  have h' := (isLimitOfDiagram_initial_nerve_fin_two_iff p c₀).1 h
  rw [h₀] at h'
  exact absurd (nerveEquiv.symm.injective h') (by decide)

end General

section Slice

open ComparisonTheorems.LimitOfDiagram InfinityCat

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- **Limits are the final objects of the slice over the diagram.**  Let `p` be a diagram of any
shape in an ∞-category `X`.  The slice `X/p` is the pullback of the slice of `Fun(K, X)` over `p`,
whose simplices are those of one dimension more that end at `p`, along the constant diagrams.  Its
objects are the cones over `p`, and a cone is final in it exactly when it is a limit of `p`, a
terminal object of the cone space.  So it does not matter that the cones form a fat slice here. -/
theorem isLimitOfDiagram_toConeOver_iff [Quasicategory X] (c : (sliceOverDiagram p) _⦋0⦌) :
    IsLimitOfDiagram p (toConeOver c) ↔ IsFinalObject c := by
  obtain ⟨φ, ψ, H, hφψ, h₀, h₁, hH, hφ⟩ := Checks.ThinSlice.exists_diagram_retraction p
  have := quasicategory_coneSpace p
  have hc : IsCofinal φ := isCofinal_of_retraction φ ψ hφψ H h₀ h₁ hH
  rw [IsLimitOfDiagram, ← isFinalObject_iff_isHomTerminal, ← hφ]
  refine ⟨fun h => ?_, fun h => (h.isCofinal_iff φ).1 hc⟩
  have hψ : IsCofinal ψ := (FoundationalLemmas.Cofinal.isCofinal_comp_iff hc ψ).1
    (hφψ ▸ FurtherTheory.isCofinal_of_rightAnodyne fun _ _ _ _ => inferInstance)
  have h' := (h.isCofinal_iff ψ).1 hψ
  rwa [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hφψ] at h'

end Slice

section Nerve

variable {C : Type u} [SmallCategory C] {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y}

/-- In the nerve of a small category, the cones over a cospan `x ⟶ y ⟵ y''`, a diagram of shape
`Λ[2, 2]`, are exactly the pullback cones of the category, and the apex of the cone of a pullback
cone `s` is the apex of `s`. -/
theorem exists_coneVertex_eq (d : (coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g))) _⦋0⦌) :
    ∃ s : PullbackCone f g, NerveFiberLegs.coneVertex s = d ∧
      coneApex d = nerveEquiv.symm s.pt :=
  ⟨_, NerveFiberLegs.coneVertex_coneOfVertex d,
    (congrArg coneApex (NerveFiberLegs.coneVertex_coneOfVertex d)).symm.trans
      (NerveFiberLegs.coneApex_coneVertex _)⟩

/-- The legs of the cone of a pullback cone `s` are the legs of `s`: its naturality square over
the arm `f` of the cospan has the composable pair `s.fst`, `f` as first triangle, and over the
arm `g` the composable pair `s.snd`, `g`. -/
theorem squareTriangle_coneSquare_coneVertex (s : PullbackCone f g) :
    squareTriangle (coneSquare (NerveFiberLegs.coneVertex s) horn₂₂.ι₀₂) 0 =
        (ComposableArrows.mk₂ s.fst f : (nerve C) _⦋2⦌) ∧
      squareTriangle (coneSquare (NerveFiberLegs.coneVertex s) horn₂₂.ι₁₂) 0 =
        (ComposableArrows.mk₂ s.snd g : (nerve C) _⦋2⦌) := by
  constructor
  · rw [NerveFiberLegs.squareTriangle_coneVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, NerveFiberLegs.coneLegsMap_app_one, nerve.δ₂_mk₂_eq]
      exact congrArg ComposableArrows.mk₁ (NerveFiberLegs.coneFunctor_leg s _ _)
    · rw [δ_app, NerveFiberLegs.coneLegsMap_app_one, nerve.δ₀_mk₂_eq]
      exact congrArg ComposableArrows.mk₁ (NerveFiberLegs.coneFunctor_inl s _)
  · rw [NerveFiberLegs.squareTriangle_coneVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, NerveFiberLegs.coneLegsMap_app_one, nerve.δ₂_mk₂_eq]
      exact congrArg ComposableArrows.mk₁ (NerveFiberLegs.coneFunctor_leg s _ _)
    · rw [δ_app, NerveFiberLegs.coneLegsMap_app_one, nerve.δ₀_mk₂_eq]
      exact congrArg ComposableArrows.mk₁ (NerveFiberLegs.coneFunctor_inr s _)

/-- Limits in the nerve of a category are limits of the category: the cone of a pullback of `C`
is a limit of the cospan in `nerve C`, so the projections of the pullback exhibit it as a limit
of the cospan. -/
theorem isLimitOfDiagram_coneVertex (s : PullbackCone f g) (hs : IsLimit s) :
    IsLimitOfDiagram _ (NerveFiberLegs.coneVertex s) :=
  NerveFiberLegs.isLimitCone_coneVertex s hs

/-- A limit in the nerve receives a morphism of cones from every pullback cone: the mapping
space of the cone space from a cone to a limit has a vertex, an edge of the cone space, and the
apex of this edge is a morphism of `C` over both legs. -/
theorem exists_lift_of_isLimitOfDiagram_coneVertex (s : PullbackCone f g)
    (h : IsLimitOfDiagram _ (NerveFiberLegs.coneVertex s)) (s' : PullbackCone f g) :
    ∃ m : s'.pt ⟶ s.pt, m ≫ s.fst = s'.fst ∧ m ≫ s.snd = s'.snd := by
  obtain ⟨E⟩ := h.nonempty_edge (NerveFiberLegs.coneVertex s')
  exact ⟨nerve.homEquiv (NerveFiberLegs.coneApexEdge E),
    NerveFiberLegs.coneApexEdge_comp E NerveFiberLegs.cv₀ NerveFiberLegs.hornCospan_app_cv₀
      s.fst s'.fst rfl rfl,
    NerveFiberLegs.coneApexEdge_comp E NerveFiberLegs.cv₁ NerveFiberLegs.hornCospan_app_cv₁
      s.snd s'.snd rfl rfl⟩

/-- In the nerve of a category with at most one morphism between two objects, the limits of a
cospan are exactly the pullbacks. -/
theorem isLimitOfDiagram_coneVertex_iff_of_isThin [Quiver.IsThin C] (s : PullbackCone f g) :
    IsLimitOfDiagram _ (NerveFiberLegs.coneVertex s) ↔ Nonempty (IsLimit s) := by
  refine ⟨fun h => ?_, fun ⟨hs⟩ => isLimitOfDiagram_coneVertex s hs⟩
  exact ⟨PullbackCone.isLimitAux s
    (fun s' => (exists_lift_of_isLimitOfDiagram_coneVertex s h s').choose)
    (fun s' => (exists_lift_of_isLimitOfDiagram_coneVertex s h s').choose_spec.1)
    (fun s' => (exists_lift_of_isLimitOfDiagram_coneVertex s h s').choose_spec.2)
    (fun _ _ _ => Subsingleton.elim _ _)⟩

end Nerve

section NerveFunctor

open HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic

variable {C : Type u} [SmallCategory C] {J : Type u} [SmallCategory J] {P : J ⥤ C}

/-- Limits in the nerve of a category are the limits of the category: for a functor `P : J ⥤ C`,
of any small shape and without any thinness hypothesis, a cone over the nerve of `P` is a limit
exactly when the cone of `P` that it presents is a limit of `P`. -/
theorem isLimitOfDiagram_nerveMap_iff (d : ConeOver (nerveMap P)) :
    IsLimitOfDiagram (nerveMap P) d ↔ Nonempty (IsLimit (coneOf d)) :=
  ⟨fun h => NerveConeConverse.isLimit_coneOf_of_isLimitCone d h,
    fun ⟨h⟩ => isLimitCone_of_isLimit d h⟩

/-- Every cone `s` of `P` gives a cone over the nerve of `P` with the same apex and legs, and that
cone is a limit exactly when `s` is. -/
theorem isLimitOfDiagram_vertexOf_iff (s : Cone P) :
    IsLimitOfDiagram (nerveMap P) (NerveConeConverse.vertexOf s) ↔ Nonempty (IsLimit s) := by
  have hpt : s.pt = (coneOf (NerveConeConverse.vertexOf s)).pt :=
    ((congrArg nerveEquiv (NerveConeConverse.coneApex_vertexOf s)).trans
      (Equiv.apply_symm_apply _ _)).symm
  have hπ : ∀ j, Arrow.mk (s.π.app j) =
      Arrow.mk ((coneOf (NerveConeConverse.vertexOf s)).π.app j) := fun j =>
    (congrArg (fun A : ComposableArrows C 1 => Arrow.mk (A.map' 0 1))
      ((edge_eq_mk₁ _).symm.trans (NerveConeConverse.legEdgeAt_vertexOf s j))).symm
  rw [isLimitOfDiagram_nerveMap_iff]
  exact ⟨fun ⟨h⟩ => ⟨isLimit_of_arrow_eq h hpt hπ⟩,
    fun ⟨h⟩ => ⟨isLimit_of_arrow_eq h hpt.symm fun j => (hπ j).symm⟩⟩

/-- The legs decide in a category that is not thin: in the nerve of the category with one object
whose arrows are the natural numbers under addition, of two cones with the same apex over the
diagram of one object, the one with leg `0` is a limit and the one with leg `1` is not. -/
theorem exists_isLimitOfDiagram_and_not_singleObj :
    ∃ (P : Discrete PUnit.{1} ⥤ SingleObj (Multiplicative ℕ))
      (c c' : ConeOver (nerveMap P)), coneApex c = coneApex c' ∧
        IsLimitOfDiagram _ c ∧ ¬ IsLimitOfDiagram _ c' := by
  let P : Discrete PUnit.{1} ⥤ SingleObj (Multiplicative ℕ) :=
    (Functor.const _).obj (SingleObj.star _)
  let leg : Multiplicative ℕ → Cone P := fun m =>
    ⟨SingleObj.star _, Discrete.natTrans fun _ => m⟩
  refine ⟨P, NerveConeConverse.vertexOf (leg 1),
    NerveConeConverse.vertexOf (leg (Multiplicative.ofAdd 1)), ?_, ?_, ?_⟩
  · rw [NerveConeConverse.coneApex_vertexOf, NerveConeConverse.coneApex_vertexOf]
  · refine (isLimitOfDiagram_vertexOf_iff _).2 ⟨IsLimit.ofExistsUnique fun s =>
      ⟨s.π.app ⟨PUnit.unit⟩, fun j => ?_, fun m hm => ?_⟩⟩
    · obtain ⟨⟨⟩⟩ := j
      exact one_mul (M := Multiplicative ℕ) _
    · exact (one_mul (M := Multiplicative ℕ) _).symm.trans (hm ⟨PUnit.unit⟩)
  · intro h
    obtain ⟨h⟩ := (isLimitOfDiagram_vertexOf_iff _).1 h
    have h₁ : Multiplicative.ofAdd 1 * h.lift (leg 1) = (1 : Multiplicative ℕ) :=
      h.fac (leg 1) ⟨PUnit.unit⟩
    have h₂ := congrArg Multiplicative.toAdd h₁
    rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h₂
    omega

end NerveFunctor

section Preorder

variable {P : Type u} [Preorder P] {x y'' y : P}

/-- In the nerve of a preorder, the limit of a cospan `x ≤ y ≥ y''` is the meet of `x` and `y''`:
a cone, whose apex lies below `x` and `y''`, is a limit exactly when its apex lies above every
common lower bound of `x` and `y''`. -/
theorem isLimitOfDiagram_coneVertex_preorder_iff {hx : x ≤ y} {hy : y'' ≤ y}
    (s : PullbackCone (homOfLE hx) (homOfLE hy)) :
    IsLimitOfDiagram _ (NerveFiberLegs.coneVertex s) ↔ ∀ b, b ≤ x → b ≤ y'' → b ≤ s.pt := by
  constructor
  · intro h b hbx hby
    obtain ⟨m, -⟩ := exists_lift_of_isLimitOfDiagram_coneVertex s h
      (PullbackCone.mk (homOfLE hbx) (homOfLE hby) (Subsingleton.elim _ _))
    exact leOfHom m
  · intro h
    exact isLimitOfDiagram_coneVertex s (PullbackCone.isLimitAux s
      (fun s' => homOfLE (h s'.pt (leOfHom s'.fst) (leOfHom s'.snd)))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
      (fun _ _ _ => Subsingleton.elim _ _))

/-- In the nerve of a meet-semilattice, the cone with apex `x ⊓ y''` over `x ≤ y ≥ y''` is a
limit. -/
theorem isLimitOfDiagram_coneVertex_inf {L : Type u} [SemilatticeInf L] {x y'' y : L}
    (hx : x ≤ y) (hy : y'' ≤ y) :
    IsLimitOfDiagram _ (NerveFiberLegs.coneVertex
      (PullbackCone.mk (f := homOfLE hx) (g := homOfLE hy)
        (homOfLE (inf_le_left : x ⊓ y'' ≤ x)) (homOfLE inf_le_right) (Subsingleton.elim _ _))) :=
  (isLimitOfDiagram_coneVertex_preorder_iff _).2 fun _ hbx hby => le_inf hbx hby

/-- In the nerve of `ℕ`, a cone over `3 ≤ 5 ≥ 4` has its apex among `0, 1, 2, 3`, and it is a
limit exactly when its apex is `3`: the cones with apex `0`, `1` or `2` are not limits. -/
theorem isLimitOfDiagram_coneVertex_nat_iff
    (s : PullbackCone (homOfLE (by decide : (3 : ℕ) ≤ 5)) (homOfLE (by decide : (4 : ℕ) ≤ 5))) :
    IsLimitOfDiagram _ (NerveFiberLegs.coneVertex s) ↔ s.pt = 3 := by
  rw [isLimitOfDiagram_coneVertex_preorder_iff]
  have h3 : s.pt ≤ 3 := leOfHom s.fst
  exact ⟨fun h => le_antisymm h3 (h 3 le_rfl (by decide)), fun h b hb _ => hb.trans h.ge⟩

/-- A limit need not have a terminal apex, and the legs matter: over `3 ≤ 5 ≥ 4` in the nerve of
`ℕ` the cone with apex `3` is a limit, and `3` is not a terminal vertex of the nerve, as `Map(4, 3)`
is empty. -/
theorem exists_isLimitOfDiagram_and_not_isHomTerminal_coneApex :
    ∃ c : (coneSpace (hornCospan.{0} (edgeOf (homOfLE (by decide : (3 : ℕ) ≤ 5)))
        (edgeOf (homOfLE (by decide : (4 : ℕ) ≤ 5))))) _⦋0⦌,
      IsLimitOfDiagram _ c ∧ ¬ IsHomTerminal (nerve ℕ) (coneApex c) := by
  let s : PullbackCone (homOfLE (by decide : (3 : ℕ) ≤ 5)) (homOfLE (by decide : (4 : ℕ) ≤ 5)) :=
    PullbackCone.mk (homOfLE (le_refl 3)) (homOfLE (by decide : (3 : ℕ) ≤ 4))
      (Subsingleton.elim _ _)
  refine ⟨NerveFiberLegs.coneVertex s, (isLimitOfDiagram_coneVertex_nat_iff s).2 rfl, fun h => ?_⟩
  rw [NerveFiberLegs.coneApex_coneVertex] at h
  exact absurd ((trivialFibrations_toUnit_homSpace_nerve_iff (4 : ℕ) 3).1
    (h (nerveEquiv.symm 4))) (by decide)

/-- So being a limit is not a property of the apex alone: a limit cone need not have a terminal
apex. -/
theorem not_forall_isHomTerminal_coneApex_of_isLimitOfDiagram :
    ¬ ∀ (K X : SSet.{0}) (p : K ⟶ X) (c : (coneSpace p) _⦋0⦌),
      IsLimitOfDiagram p c → IsHomTerminal X (coneApex c) := fun h => by
  obtain ⟨c, hc, hn⟩ := exists_isLimitOfDiagram_and_not_isHomTerminal_coneApex
  exact hn (h _ _ _ c hc)

/-- A diagram that is not empty and has a limit: the cospan `3 ≤ 5 ≥ 4` in the nerve of `ℕ`.  The
diagram is the target of the legs of a cone: were it their source, the cone would be an upper
bound of `3`, `5` and `4`, and the upper bounds in `ℕ` have no greatest element. -/
theorem exists_isLimitOfDiagram_cospan_nat :
    ∃ c : ConeOver (hornCospan.{0} (nerve.edgeMk (homOfLE (by decide : (3 : ℕ) ≤ 5)))
        (nerve.edgeMk (homOfLE (by decide : (4 : ℕ) ≤ 5)))),
      IsLimitOfDiagram _ c :=
  let ⟨c, hc, _⟩ := exists_isLimitOfDiagram_and_not_isHomTerminal_coneApex
  ⟨c, hc⟩

end Preorder

section Spaces

/-- In the ∞-category of spaces, the point is the limit of the constant diagram at the point, of
any shape `K`: every cone with apex the point over this diagram is a limit, and there is such a
cone. -/
theorem isLimitOfDiagram_const_point {K : SSet.{u + 1}}
    {p : K ⟶ infinityCategoryOfSpaces.{u}} (hp : p = const kanComplexNerve.point.{u}) :
    (∀ c : (coneSpace p) _⦋0⦌, coneApex c = kanComplexNerve.point.{u} → IsLimitOfDiagram p c) ∧
      ∃ c : (coneSpace p) _⦋0⦌, coneApex c = kanComplexNerve.point.{u} :=
  ⟨fun _ hc => ConeOverPoint.isLimitCone_of_apex hp hc,
    ConeOverPoint.ptCone hp, ConeOverPoint.coneApex_ptCone hp⟩

end Spaces

end SSet
