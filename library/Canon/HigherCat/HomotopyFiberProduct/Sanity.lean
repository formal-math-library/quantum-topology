import Canon.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.BaseChange
import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Lemmas.FurtherTheory.RelativeMapping.NerveFibreProduct

/-!
# Tests of the homotopy fibre product of simplicial sets

The homotopy fibre product `HigherCat.hoPullback f g` is tested through its points: they are the
triples of a point `x`, a point `y` and a path from `f x` to `g y`. This is stated for maps from
an arbitrary simplicial set (existence and uniqueness of the map with given components) and for
vertices, where a path is an edge. The two vertices of `Δ[1]` show the direction of the path
and the difference with the ordinary fibre product; over a point the homotopy fibre product is
the product.

For groupoids it is the category of triples `(c, d, s)` of two objects and an isomorphism of their
images; so the loops in the classifying space of a group are the elements of the group. Topological
spaces are compared in `Canon.Lemmas.ComplementaryLemmas.TopologicalFibreProduct`. It is not imported here,
because its notation for geometric realization would clash with the test files above this one.

For Kan complexes it is the homotopy fibre product of homotopy theory: it is again a Kan
complex, its projection to the product is a Kan fibration, and it is invariant under weak
homotopy equivalences in each of its two variables and in the base, hence under the three
vertical weak homotopy equivalences of a commutative diagram, and under homotopies of the maps.
When `f` or `g` is a Kan
fibration, for maps between any simplicial sets, the ordinary fibre product of `f` and `g`
includes into the homotopy fibre product by a weak homotopy equivalence.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

variable {K W X X' Y Y' Z Z' : SSet.{u}}

/-! ### Points of the homotopy fibre product -/

/-- The path of a point of the homotopy fibre product starts at the image of its component
in `X`. -/
theorem hoPullback_fst_comp (f : X ⟶ Z) (g : Y ⟶ Z) :
    hoPullback.fst f g ≫ f = hoPullback.path f g ≫ pathSpace.ev Z 0 := by
  have h := congrArg (· ≫ CartesianMonoidalCategory.fst Z Z)
    (pullback.condition (f := lift (fst X Y ≫ f) (snd X Y ≫ g))
      (g := lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)))
  simp only [Category.assoc, lift_fst] at h
  exact (Category.assoc _ _ _).trans h

/-- The path of a point of the homotopy fibre product ends at the image of its component
in `Y`. -/
theorem hoPullback_snd_comp (f : X ⟶ Z) (g : Y ⟶ Z) :
    hoPullback.snd f g ≫ g = hoPullback.path f g ≫ pathSpace.ev Z 1 := by
  have h := congrArg (· ≫ CartesianMonoidalCategory.snd Z Z)
    (pullback.condition (f := lift (fst X Y ≫ f) (snd X Y ≫ g))
      (g := lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)))
  simp only [Category.assoc, lift_snd] at h
  exact (Category.assoc _ _ _).trans h

/-- A map into the homotopy fibre product of `f` and `g` is the same thing as a map `a` to `X`,
a map `b` to `Y` and a family of paths in `Z` from `a ≫ f` to `b ≫ g`. -/
theorem existsUnique_hom_hoPullback (f : X ⟶ Z) (g : Y ⟶ Z) (a : K ⟶ X) (b : K ⟶ Y)
    (p : K ⟶ pathSpace Z) (h₀ : a ≫ f = p ≫ pathSpace.ev Z 0)
    (h₁ : b ≫ g = p ≫ pathSpace.ev Z 1) :
    ∃! φ : K ⟶ hoPullback f g, φ ≫ hoPullback.fst f g = a ∧ φ ≫ hoPullback.snd f g = b ∧
      φ ≫ hoPullback.path f g = p := by
  have hc : lift a b ≫ lift (fst X Y ≫ f) (snd X Y ≫ g) =
      p ≫ lift (pathSpace.ev Z 0) (pathSpace.ev Z 1) := by
    ext : 1
    · simp only [Category.assoc, lift_fst, lift_fst_assoc]; exact h₀
    · simp only [Category.assoc, lift_snd, lift_snd_assoc]; exact h₁
  refine ⟨pullback.lift (lift a b) p hc, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)
  · exact pullback.lift_snd _ _ _
  · rintro ψ ⟨h1, h2, h3⟩
    refine pullback.hom_ext ?_ (h3.trans (pullback.lift_snd _ _ _).symm)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans (h1.trans
        ((pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)).symm)
    · exact (Category.assoc _ _ _).trans (h2.trans
        ((pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)).symm)

/-- The vertices of the homotopy fibre product: there is one over the vertices `x` of `X` and
`y` of `Y` exactly when `Z` has an edge from `f x` to `g y`. -/
theorem exists_vertex_hoPullback_iff (f : X ⟶ Z) (g : Y ⟶ Z) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (∃ v : (hoPullback f g) _⦋0⦌, (hoPullback.fst f g).app _ v = x ∧
      (hoPullback.snd f g).app _ v = y) ↔ Nonempty (SSet.Edge (f.app _ x) (g.app _ y)) := by
  rw [← pathSpace.exists_hom_iff_nonempty_edge]
  constructor
  · rintro ⟨v, rfl, rfl⟩
    refine ⟨SSet.yonedaEquiv.symm v ≫ hoPullback.path f g, ?_, ?_⟩
    · rw [Category.assoc, ← hoPullback_fst_comp, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_zero]
      rfl
    · rw [Category.assoc, ← hoPullback_snd_comp, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_zero]
      rfl
  · rintro ⟨p, h₀, h₁⟩
    obtain ⟨φ, ⟨h1, h2, -⟩, -⟩ := existsUnique_hom_hoPullback f g (SSet.const x) (SSet.const y) p
      (by rw [SSet.const_comp, h₀]) (by rw [SSet.const_comp, h₁])
    refine ⟨SSet.yonedaEquiv φ, ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, h1, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp, h2, SSet.yonedaEquiv_const]

/-- The vertices of the homotopy fibre product over the vertices `x` of `X` and `y` of `Y`
correspond to the edges of `Z` from `f x` to `g y`. -/
theorem nonempty_vertex_hoPullback_equiv_edge (f : X ⟶ Z) (g : Y ⟶ Z) (x : X _⦋0⦌)
    (y : Y _⦋0⦌) :
    Nonempty ({v : (hoPullback f g) _⦋0⦌ // (hoPullback.fst f g).app _ v = x ∧
      (hoPullback.snd f g).app _ v = y} ≃ SSet.Edge (f.app _ x) (g.app _ y)) := by
  have inj : Function.Injective (pathSpace.ofHom (Z := Z)) := by
    intro γ γ' h
    have h' := congrArg (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·)
      (MonoidalClosed.curry_injective h)
    simpa using h'
  have src (γ : Δ[1] ⟶ Z) : pathSpace.ofHom γ ≫ pathSpace.ev Z 0 =
      SSet.yonedaEquiv.symm (Z.δ 1 (SSet.yonedaEquiv γ)) := by
    rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  have tgt (γ : Δ[1] ⟶ Z) : pathSpace.ofHom γ ≫ pathSpace.ev Z 1 =
      SSet.yonedaEquiv.symm (Z.δ 0 (SSet.yonedaEquiv γ)) := by
    rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  have key (v : (hoPullback f g) _⦋0⦌) := pathSpace.exists_ofHom_eq
    (SSet.yonedaEquiv.symm v ≫ hoPullback.path f g)
  choose γ hγ using key
  refine ⟨Equiv.ofBijective (fun v => SSet.Edge.mk (SSet.yonedaEquiv (γ v.1)) ?_ ?_)
    ⟨fun v v' h => ?_, fun e => ?_⟩⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← src, hγ, Category.assoc, ← hoPullback_fst_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun a => SSet.yonedaEquiv.symm (f.app _ a)) v.2.1
  · apply SSet.yonedaEquiv.symm.injective
    rw [← tgt, hγ, Category.assoc, ← hoPullback_snd_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun b => SSet.yonedaEquiv.symm (g.app _ b)) v.2.2
  · have h' : γ v.1 = γ v'.1 := SSet.yonedaEquiv.injective (congrArg SSet.Edge.edge h)
    refine Subtype.ext (SSet.yonedaEquiv.symm.injective ?_)
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, v.2.1, v'.2.1]
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, v.2.2, v'.2.2]
    · rw [← hγ, ← hγ, h']
  · obtain ⟨φ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_hom_hoPullback f g (SSet.yonedaEquiv.symm x)
      (SSet.yonedaEquiv.symm y) (pathSpace.ofHom (SSet.yonedaEquiv.symm e.edge))
      (by rw [src, Equiv.apply_symm_apply, e.src_eq, SSet.yonedaEquiv_symm_comp])
      (by rw [tgt, Equiv.apply_symm_apply, e.tgt_eq, SSet.yonedaEquiv_symm_comp])
    refine ⟨⟨SSet.yonedaEquiv φ, ?_, ?_⟩, SSet.Edge.ext ?_⟩
    · rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
    · have h : γ (SSet.yonedaEquiv φ) = SSet.yonedaEquiv.symm e.edge :=
        inj (by rw [hγ, Equiv.symm_apply_apply, h₃])
      exact (congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)

/-! ### The comparison map of a commuting square -/

/-- The comparison map of a commuting square sends a point `w` to the triple of `a w`, `b w`
and the constant path at `f (a w)`. -/
theorem hoPullback_lift_comp {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : a ≫ f = b ≫ g) :
    hoPullback.lift w ≫ hoPullback.fst f g = a ∧ hoPullback.lift w ≫ hoPullback.snd f g = b ∧
      hoPullback.lift w ≫ hoPullback.path f g = a ≫ f ≫ pathSpace.const Z :=
  ⟨(pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _),
    (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _), pullback.lift_snd _ _ _⟩

/-! ### The two vertices of `Δ[1]` -/

/-- The homotopy fibre product of the vertex `0` and the vertex `1` of `Δ[1]` has a point: the
edge from `0` to `1`. -/
theorem nonempty_hoPullback_vertex_zero_one (f g : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (hf : f = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (hg : g = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) :
    Nonempty ((hoPullback f g) _⦋0⦌) := by
  subst hf hg
  obtain ⟨v, -⟩ := (exists_vertex_hoPullback_iff
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 0)).2
    ((stdSimplex_nonempty_edge_iff (n := 1) 0 1).2 (by decide))
  exact ⟨v⟩

/-- The homotopy fibre product of the vertex `1` and the vertex `0` of `Δ[1]`, in this order, is
empty: paths go from the first map to the second, and `Δ[1]` has no edge from `1` to `0`. -/
theorem isEmpty_hoPullback_vertex_one_zero (f g : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (hf : f = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (hg : g = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) :
    IsEmpty ((hoPullback g f) _⦋0⦌) := by
  subst hf hg
  refine ⟨fun v => ?_⟩
  have h := (exists_vertex_hoPullback_iff
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) _ _).1
    ⟨v, rfl, rfl⟩
  exact absurd ((stdSimplex_nonempty_edge_iff (n := 1) 1 0).1 h) (by decide)

/-- The homotopy fibre product differs from the ordinary fibre product: for the vertex `0` and
the vertex `1` of `Δ[1]` the ordinary fibre product is empty and the homotopy fibre product is
not. -/
theorem isEmpty_pullback_and_nonempty_hoPullback_vertex_zero_one
    (f g : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (hf : f = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (hg : g = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) :
    IsEmpty ((pullback f g) _⦋0⦌) ∧ Nonempty ((hoPullback f g) _⦋0⦌) := by
  refine ⟨?_, nonempty_hoPullback_vertex_zero_one f g hf hg⟩
  subst hf hg
  refine ⟨fun v => ?_⟩
  have h := congrArg (fun φ => (SSet.yonedaEquiv φ : (Δ[1] : SSet.{u}) _⦋0⦌) 0)
    (congrArg (SSet.yonedaEquiv.symm v ≫ ·)
      (pullback.condition
        (f := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
        (g := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))))
  simp only [SSet.comp_const, SSet.yonedaEquiv_const] at h
  exact absurd h (by decide)

/-! ### Over a point -/

/-- Over the point `Δ[0]` the homotopy fibre product is the product: the two projections
identify `hoPullback f g` with `X ⊗ Y`, as every path in a point is constant. -/
theorem isIso_lift_fst_snd_hoPullback (f : X ⟶ Δ[0]) (g : Y ⟶ Δ[0]) :
    IsIso (lift (hoPullback.fst f g) (hoPullback.snd f g)) := by
  have hpath : ∀ {K : SSet.{u}} (p q : K ⟶ pathSpace (Δ[0] : SSet.{u})), p = q := by
    intro K p q
    apply MonoidalClosed.uncurry_injective
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨φ, ⟨h1, h2, -⟩, -⟩ := existsUnique_hom_hoPullback f g (fst X Y) (snd X Y)
    (MonoidalClosed.curry (SSet.stdSimplex.isTerminalObj₀.from _))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨φ, ?_, ?_⟩
  · obtain ⟨ψ, -, huniq⟩ := existsUnique_hom_hoPullback f g (hoPullback.fst f g)
      (hoPullback.snd f g) (hoPullback.path f g) (hoPullback_fst_comp f g)
      (hoPullback_snd_comp f g)
    rw [huniq (𝟙 _) ⟨Category.id_comp _, Category.id_comp _, Category.id_comp _⟩]
    exact huniq _ ⟨by rw [Category.assoc, h1, lift_fst], by rw [Category.assoc, h2, lift_snd],
      hpath _ _⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, h1, Category.id_comp]
    · rw [Category.assoc, lift_snd, h2, Category.id_comp]

/-! ### Groupoids -/

/-- Over a groupoid the homotopy fibre product is the categorical one: for functors `F : C ⥤ G`
and `F' : D ⥤ G` to a groupoid, the nerve of the category of triples of an object `c` of `C`, an
object `d` of `D` and an isomorphism `F c ≅ F' d` is the homotopy fibre product of the nerves, by
an isomorphism that commutes with the projections. -/
theorem exists_isIso_nerve_hoPullback {C D G : Type u} [Category.{u} C] [Category.{u} D]
    [Groupoid.{u} G] (F : C ⥤ G) (F' : D ⥤ G) :
    ∃ φ : nerve (CategoricalPullback F F') ⟶ hoPullback (nerveMap F) (nerveMap F'), IsIso φ ∧
      φ ≫ hoPullback.fst _ _ = nerveMap (CategoricalPullback.π₁ F F') ∧
      φ ≫ hoPullback.snd _ _ = nerveMap (CategoricalPullback.π₂ F F') :=
  ⟨_, FurtherTheory.RelativeMapping.isIso_nerveToHoPullback F F', hoPullback.mk_fst _ _ _ _ _,
    hoPullback.mk_snd _ _ _ _ _⟩

/-- Loops. The nerve of a group `G` is a Kan complex with one vertex; the homotopy fibre product of
this vertex with itself has one vertex for each element of `G`, whereas the ordinary fibre product
is a point. -/
theorem nonempty_vertex_hoPullback_nerve_singleObj_equiv (G : Type u) [Group G]
    (p : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G)) :
    SSet.KanComplex (nerve (SingleObj G)) ∧ Nonempty ((hoPullback p p) _⦋0⦌ ≃ G) ∧
      IsIso (pullback.fst p p) := by
  have : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) :=
    ⟨fun _ _ => SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)⟩
  have : Mono p := SSet.stdSimplex.isTerminalObj₀.mono_from p
  obtain ⟨e⟩ := nonempty_vertex_hoPullback_equiv_edge p p (SSet.stdSimplex.obj₀Equiv.symm 0)
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine ⟨kanComplex_nerve_of_groupoid _, ⟨?_⟩, inferInstance⟩
  exact (Equiv.subtypeUnivEquiv fun v => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm.trans
    (e.trans nerve.homEquiv)

/-! ### Kan complexes and Kan fibrations -/

/-- The homotopy fibre product of maps between Kan complexes is a Kan complex. -/
theorem kanComplex_hoPullback_of_kanComplex (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] : SSet.KanComplex (hoPullback f g) :=
  kanComplex_hoPullback f g

/-- When `Z` is a Kan complex, the projection of the homotopy fibre product of `f : X ⟶ Z` and
`g : Y ⟶ Z` to the product `X × Y` is a Kan fibration. -/
theorem fibration_lift_hoPullback_fst_snd (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex Z] :
    Fibration (lift (hoPullback.fst f g) (hoPullback.snd f g)) :=
  fibration_hoPullback_fst_snd f g

/-- The homotopy fibre product is invariant under weak homotopy equivalences of Kan complexes in
its first variable: for a weak homotopy equivalence `e : X' ⟶ X` between Kan complexes and maps
`f : X ⟶ Z`, `g : Y ⟶ Z` with `Y` and `Z` Kan complexes, some weak homotopy equivalence from the
homotopy fibre product of `e ≫ f` and `g` to that of `f` and `g` commutes with the projections
to `X'`, `X` and to `Y`. -/
theorem exists_isWeakEquivalence_hoPullback_comp {e : X' ⟶ X} (he : IsWeakEquivalence e)
    (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X'] [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] :
    ∃ φ : hoPullback (e ≫ f) g ⟶ hoPullback f g, IsWeakEquivalence φ ∧
      φ ≫ hoPullback.fst f g = hoPullback.fst (e ≫ f) g ≫ e ∧
      φ ≫ hoPullback.snd f g = hoPullback.snd (e ≫ f) g :=
  ⟨_, isWeakEquivalence_hoPullback_map_fst he f g, hoPullback.map_fst _ _ _ _ _,
    (hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _)⟩

/-- The same invariance in the second variable: for a weak homotopy equivalence `e : Y' ⟶ Y`
between Kan complexes and maps `f : X ⟶ Z`, `g : Y ⟶ Z` with `X` and `Z` Kan complexes, some
weak homotopy equivalence from the homotopy fibre product of `f` and `e ≫ g` to that of `f` and
`g` commutes with the projections to `X` and to `Y'`, `Y`. -/
theorem exists_isWeakEquivalence_hoPullback_comp_right {e : Y' ⟶ Y} (he : IsWeakEquivalence e)
    (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X] [SSet.KanComplex Y'] [SSet.KanComplex Y]
    [SSet.KanComplex Z] :
    ∃ φ : hoPullback f (e ≫ g) ⟶ hoPullback f g, IsWeakEquivalence φ ∧
      φ ≫ hoPullback.fst f g = hoPullback.fst f (e ≫ g) ∧
      φ ≫ hoPullback.snd f g = hoPullback.snd f (e ≫ g) ≫ e := by
  obtain ⟨c, hec, hce⟩ := he.exists_homotopyInverse
  have := fibration_hoPullback_snd f g
  exact ⟨_, isWeakEquivalence_of_isPullback_of_homotopyInverse c hec hce
      (isPullback_hoPullback_map_snd e f g),
    (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _), hoPullback.map_snd _ _ _ _ _⟩

/-- The same invariance in the base: for a weak homotopy equivalence `e : Z ⟶ Z'` between Kan
complexes and maps `f : X ⟶ Z`, `g : Y ⟶ Z` from Kan complexes, some weak homotopy equivalence
from the homotopy fibre product of `f` and `g` to that of `f ≫ e` and `g ≫ e` commutes with the
projections to `X` and to `Y`. -/
theorem exists_isWeakEquivalence_hoPullback_comp_base {e : Z ⟶ Z'} (he : IsWeakEquivalence e)
    (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    [SSet.KanComplex Z'] :
    ∃ φ : hoPullback f g ⟶ hoPullback (f ≫ e) (g ≫ e), IsWeakEquivalence φ ∧
      φ ≫ hoPullback.fst (f ≫ e) (g ≫ e) = hoPullback.fst f g ∧
      φ ≫ hoPullback.snd (f ≫ e) (g ≫ e) = hoPullback.snd f g :=
  ⟨_, isWeakEquivalence_hoPullback_map_base he (Category.id_comp _).symm
      (Category.id_comp _).symm,
    (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _),
    (hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _)⟩

/-- The homotopy fibre product is a homotopy invariant, in the form of the source: for a
commutative diagram of Kan complexes with rows `X ⟶ Z ⟵ Y` and `X' ⟶ Z' ⟵ Y'` whose three
vertical maps `α`, `γ`, `β` are weak homotopy equivalences, some weak homotopy equivalence
from the homotopy fibre product of the first row to that of the second commutes with the
projections, through `α` and `β`. -/
theorem exists_isWeakEquivalence_hoPullback_of_comm {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'}
    (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ)
    (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z') (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') [SSet.KanComplex X] [SSet.KanComplex X'] [SSet.KanComplex Y]
    [SSet.KanComplex Y'] [SSet.KanComplex Z] [SSet.KanComplex Z'] :
    ∃ φ : hoPullback f g ⟶ hoPullback f' g', IsWeakEquivalence φ ∧
      φ ≫ hoPullback.fst f' g' = hoPullback.fst f g ≫ α ∧
      φ ≫ hoPullback.snd f' g' = hoPullback.snd f g ≫ β := by
  have key : ∀ (a : X ⟶ Z') (b : Y ⟶ Z'), a = α ≫ f' → b = β ≫ g' →
      (∃ φ : hoPullback f g ⟶ hoPullback a b, IsWeakEquivalence φ ∧
        φ ≫ hoPullback.fst a b = hoPullback.fst f g ∧
        φ ≫ hoPullback.snd a b = hoPullback.snd f g) →
      ∃ φ : hoPullback f g ⟶ hoPullback f' g', IsWeakEquivalence φ ∧
        φ ≫ hoPullback.fst f' g' = hoPullback.fst f g ≫ α ∧
        φ ≫ hoPullback.snd f' g' = hoPullback.snd f g ≫ β := by
    rintro a b rfl rfl ⟨φ₁, h₁, h₁f, h₁s⟩
    obtain ⟨φ₂, h₂, h₂f, h₂s⟩ := exists_isWeakEquivalence_hoPullback_comp hα f' (β ≫ g')
    obtain ⟨φ₃, h₃, h₃f, h₃s⟩ := exists_isWeakEquivalence_hoPullback_comp_right hβ f' g'
    refine ⟨φ₁ ≫ φ₂ ≫ φ₃, h₁.comp (h₂.comp h₃), ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, h₃f, h₂f, ← Category.assoc, h₁f]
    · rw [Category.assoc, Category.assoc, h₃s, ← Category.assoc φ₂, h₂s, ← Category.assoc, h₁s]
  exact key _ _ hf hg (exists_isWeakEquivalence_hoPullback_comp_base hγ f g)

/-- Homotopic maps have equivalent homotopy fibre products. For a family of paths `h : X ⟶ Z^{Δ[1]}`
between Kan complexes and a map `g : Y ⟶ Z` some simplicial set maps by weak homotopy
equivalences to the homotopy fibre product of the starts of the paths with `g` and to that of
their ends with `g`, and the two maps have the same projections to `X` and to `Y`. -/
theorem exists_isWeakEquivalence_hoPullback_of_homotopy (h : X ⟶ pathSpace Z) (g : Y ⟶ Z)
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] :
    ∃ (P : SSet.{u}) (φ₀ : P ⟶ hoPullback (h ≫ pathSpace.ev Z 0) g)
      (φ₁ : P ⟶ hoPullback (h ≫ pathSpace.ev Z 1) g),
      IsWeakEquivalence φ₀ ∧ IsWeakEquivalence φ₁ ∧
      φ₀ ≫ hoPullback.fst _ _ = φ₁ ≫ hoPullback.fst _ _ ∧
      φ₀ ≫ hoPullback.snd _ _ = φ₁ ≫ hoPullback.snd _ _ := by
  have hK : SSet.KanComplex (pathSpace Z) := by
    have := fibration_lift_pathSpace_ev Z
    have := kanComplex_tensor Z Z
    exact isFibrant_of_fibration (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
  have h₀ : IsWeakEquivalence (pathSpace.ev Z 0) := by
    refine isWeakEquivalence_of_homotopyInverse _ (pathSpace.const Z) ?_ ?_
    · refine HomotopyClass.mk_eq_of_homotopy
        { h := pathSpace.contraction Z
          h₀ := pathSpace.ι₀_contraction Z
          h₁ := pathSpace.ι₁_contraction Z
          rel := ?_ }
      ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
    · rw [pathSpace.const_ev]
  have h₁ : IsWeakEquivalence (pathSpace.ev Z 1) := by
    refine isWeakEquivalence_of_homotopyInverse _ (pathSpace.const Z) ?_ ?_
    · refine (HomotopyClass.mk_eq_of_homotopy
        { h := pathSpace.contractionEnd Z
          h₀ := pathSpace.ι₀_contractionEnd Z
          h₁ := pathSpace.ι₁_contractionEnd Z
          rel := ?_ }).symm
      ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
    · rw [pathSpace.const_ev]
  have key (i : Fin 2) (hi : IsWeakEquivalence (pathSpace.ev Z i)) :
      ∃ φ : hoPullback h (g ≫ pathSpace.const Z) ⟶ hoPullback (h ≫ pathSpace.ev Z i) g,
        IsWeakEquivalence φ ∧ φ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ∧
        φ ≫ hoPullback.snd _ _ = hoPullback.snd _ _ := by
    have e : (g ≫ pathSpace.const Z) ≫ pathSpace.ev Z i = g := by
      rw [Category.assoc, pathSpace.const_ev, Category.comp_id]
    have := exists_isWeakEquivalence_hoPullback_comp_base hi h (g ≫ pathSpace.const Z)
    rwa [e] at this
  obtain ⟨φ₀, w₀, f₀, s₀⟩ := key 0 h₀
  obtain ⟨φ₁, w₁, f₁, s₁⟩ := key 1 h₁
  exact ⟨_, φ₀, φ₁, w₀, w₁, f₀.trans f₁.symm, s₀.trans s₁.symm⟩

/-- For a pullback square of `f` and a Kan fibration `g`, the comparison map from the corner
into the homotopy fibre product of `f` and `g`, by constant paths, is a weak homotopy
equivalence; no condition on the simplicial sets is needed. The homotopy fibre product is the
pullback along `g` of the mapping path space of `f`, onto which `X` includes with a homotopy
inverse, and such inclusions stay weak homotopy equivalences under base change along Kan
fibrations. -/
theorem isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration g] (h : IsPullback a b f g) :
    IsWeakEquivalence (hoPullback.lift h.w) := by
  have hf : f ≫ 𝟙 Z = 𝟙 X ≫ f := by simp
  have hg : g ≫ 𝟙 Z = g ≫ 𝟙 Z := rfl
  have sq : ∀ (g' : Y ⟶ Z) (e : g' ≫ 𝟙 Z = g ≫ 𝟙 Z),
      IsPullback (hoPullback.map (f := f) (g := g') (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z) hf e)
        (hoPullback.snd f g') (hoPullback.snd f (𝟙 Z)) g := by
    intro g' e
    obtain rfl : g' = g ≫ 𝟙 Z := by simpa using e
    exact isPullback_hoPullback_map_snd g f (𝟙 Z)
  have sq' := sq g hg
  have : Fibration (hoPullback.map (f := f) (g := g) (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z) hf hg) :=
    fibration_of_isPullback sq'.flip
  refine isWeakEquivalence_of_isPullback_of_homotopyInverse
    (p := hoPullback.map (f := f) (g := g) (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z) hf hg)
    (f := hoPullback.lift (a := 𝟙 X) (b := f) (f := f) (g := 𝟙 Z) (by simp))
    (hoPullback.fst f (𝟙 Z)) ?_ ?_ (q := a) ?_
  · rw [hoPullback.lift_fst]
  · refine HomotopyClass.mk_eq_of_homotopy
      { h := hoPullback.deformation f
        h₀ := hoPullback.ι₀_deformation f
        h₁ := hoPullback.ι₁_deformation f
        rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · refine IsPullback.of_right ?_ ?_ sq'.flip
    · rw [hoPullback.lift_snd, hoPullback.lift_snd]
      exact h.flip
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, hoPullback.lift_fst_assoc, Category.assoc,
          hoPullback.lift_fst]
      · rw [Category.assoc, hoPullback.map_snd, hoPullback.lift_snd_assoc, Category.assoc,
          hoPullback.lift_snd, h.w]
      · rw [Category.assoc, hoPullback.map_path, hoPullback.lift_path_assoc, Category.assoc,
          hoPullback.lift_path, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp]

/-- The same with the Kan fibration on the other side: for a pullback square of a Kan fibration
`f` and a map `g`, the comparison map from the corner into the homotopy fibre product of `f` and
`g`, by constant paths, is a weak homotopy equivalence; no condition on the simplicial sets is
needed. Here the homotopy fibre product is the pullback along `f` of the mapping path space of
`g` with the paths ending on `Y`. -/
theorem isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration f] (h : IsPullback a b f g) :
    IsWeakEquivalence (hoPullback.lift h.w) := by
  have hf : f ≫ 𝟙 Z = f ≫ 𝟙 Z := rfl
  have hg : g ≫ 𝟙 Z = 𝟙 Y ≫ g := by simp
  have sq : ∀ (f' : X ⟶ Z) (e : f' ≫ 𝟙 Z = f ≫ 𝟙 Z),
      IsPullback (hoPullback.map (f := f') (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) e hg)
        (hoPullback.fst f' g) (hoPullback.fst (𝟙 Z) g) f := by
    intro f' e
    obtain rfl : f' = f ≫ 𝟙 Z := by simpa using e
    exact isPullback_hoPullback_map_fst f (𝟙 Z) g
  have sq' := sq f hf
  have : Fibration (hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) hf hg) :=
    fibration_of_isPullback sq'.flip
  refine isWeakEquivalence_of_isPullback_of_homotopyInverse
    (p := hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) hf hg)
    (f := hoPullback.lift (a := g) (b := 𝟙 Y) (f := 𝟙 Z) (g := g) (by simp))
    (hoPullback.snd (𝟙 Z) g) ?_ ?_ (q := b) ?_
  · rw [hoPullback.lift_snd]
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := hoPullback.deformationEnd g
        h₀ := hoPullback.ι₀_deformationEnd g
        h₁ := hoPullback.ι₁_deformationEnd g
        rel := ?_ }).symm
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · refine IsPullback.of_right ?_ ?_ sq'.flip
    · rw [hoPullback.lift_fst, hoPullback.lift_fst]
      exact h
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, hoPullback.lift_fst_assoc, Category.assoc,
          hoPullback.lift_fst, h.w]
      · rw [Category.assoc, hoPullback.map_snd, hoPullback.lift_snd_assoc, Category.assoc,
          hoPullback.lift_snd]
      · rw [Category.assoc, hoPullback.map_path, hoPullback.lift_path_assoc, Category.assoc,
          hoPullback.lift_path, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp, reassoc_of% h.w]

/-! ### Simplicial sets that are not Kan complexes -/

/-- For simplicial sets that are not Kan complexes the construction is not invariant under weak
homotopy equivalences: the interval maps to the point by one, the homotopy fibre product over
the interval of its vertices `1` and `0` is empty, and the one over the point is not. -/
theorem isWeakEquivalence_and_isEmpty_and_nonempty_hoPullback_interval
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
    IsWeakEquivalence e ∧
      IsEmpty ((hoPullback
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌) ∧
      Nonempty ((hoPullback
        ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e)
        ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e))
          _⦋0⦌) := by
  obtain rfl : e = SSet.stdSimplex.isTerminalObj₀.from _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨isWeakEquivalence_stdSimplex_one_from, isEmpty_hoPullback_vertex_one_zero _ _ rfl rfl, ?_⟩
  obtain ⟨φ, -, -⟩ := existsUnique_hom_hoPullback
    ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.stdSimplex.isTerminalObj₀.from _)
    ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.stdSimplex.isTerminalObj₀.from _)
    (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (pathSpace.const _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨SSet.yonedaEquiv φ⟩

/-! ### Homotopy fibres -/

/-- The vertices of the homotopy fibre of `f` over `z`: there is one over the vertex `x` of `X`
exactly when `Z` has an edge from `f x` to `z`. -/
theorem exists_vertex_hoFiber_iff (f : X ⟶ Z) (z : Z _⦋0⦌) (x : X _⦋0⦌) :
    (∃ v : (hoFiber f z) _⦋0⦌, (hoPullback.fst f (SSet.const z : Δ[0] ⟶ Z)).app _ v = x) ↔
      Nonempty (SSet.Edge (f.app _ x) z) := by
  have h := exists_vertex_hoPullback_iff f (SSet.const z : Δ[0] ⟶ Z) x
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [const_app_vertex] at h
  rw [← h]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, hv, SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)⟩
  · rintro ⟨v, hv, -⟩
    exact ⟨v, hv⟩

/-- The homotopy fibre of `f` over `z` has a vertex exactly when some vertex of `X` has an edge of
`Z` from its image to `z`. -/
theorem nonempty_vertex_hoFiber_iff (f : X ⟶ Z) (z : Z _⦋0⦌) :
    Nonempty ((hoFiber f z) _⦋0⦌) ↔ ∃ x, Nonempty (SSet.Edge (f.app _ x) z) :=
  ⟨fun ⟨v⟩ => ⟨_, (exists_vertex_hoFiber_iff f z _).1 ⟨v, rfl⟩⟩,
    fun ⟨x, hx⟩ => ⟨((exists_vertex_hoFiber_iff f z x).2 hx).choose⟩⟩

end HigherCat
