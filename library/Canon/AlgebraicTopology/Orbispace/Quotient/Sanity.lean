import Canon.AlgebraicTopology.Orbispace.Quotient

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet.GSpaceSanity

/-- Evaluating a constant diagram at any vertex returns the original value. -/
private theorem constDiagram_comp_evalAt {K C : SSet.{u}} (k : K _⦋0⦌) :
    constDiagram K C ≫ evalAt C k = 𝟙 C := by
  have h : lift (const k) (𝟙 C) ≫ K ◁ curry (snd K C) = lift (const k) (curry (snd K C)) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [evalAt, constDiagram, ← Category.assoc, comp_lift, comp_const, Category.comp_id, ← h,
    Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- Restriction along `f` followed by evaluation at `k` is evaluation at `f k`. -/
private theorem pre_comp_evalAt {A B C : SSet.{u}} (f : B ⟶ A) (k : B _⦋0⦌) :
    (pre f).app C ≫ evalAt C k = evalAt C (f.app _ k) := by
  have h : lift (const k) ((pre f).app C) = lift (const k) (𝟙 _) ≫ B ◁ (pre f).app C := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [evalAt, evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, h,
    Category.assoc, id_tensor_pre_app_comp_ev, ← Category.assoc, lift_whiskerRight, const_comp]

/-- The empty simplicial set `⊥ ⊆ Δ[0]` is a Kan complex. -/
private instance kanComplex_botStdSimplexZero :
    KanComplex ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) :=
  KanComplex.iff.2 fun _ i f _ ↦ by
    have := ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.obj₀Equiv.symm 0)).2
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at this

/-- A vertex lies in a full subcomplex exactly when it satisfies the predicate. -/
private theorem mem_fullSubcomplex_iff {X : SSet.{u}} (S : X _⦋0⦌ → Prop) (x : X _⦋0⦌) :
    x ∈ (fullSubcomplex X S).obj (Opposite.op ⦋0⦌) ↔ S x := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · have := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, Functor.map_id_apply]

/-- The constant `G`-space at a space `K` (the trivial `G`-action). -/
abbrev constGSpace (G : Type u) [Group G] (K : kanComplexNerve.{u} _⦋0⦌) : GSpace G :=
  (constDiagram _ kanComplexNerve.{u}).app (Opposite.op ⦋0⦌) K

/-- The vertex `∅` of `S`. -/
abbrev emptySpace : kanComplexNerve.{0} _⦋0⦌ :=
  kanComplexNerve.vertexOf ⟨(⊥ : (Δ[0] : SSet.{0}).Subcomplex), inferInstance⟩

/-- The symmetric group `S₃`. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

/-- Distinct subgroups give distinct orbits `G/H` of `N(Orbit(G))`: a `G`-space sees every
subgroup, not only the underlying space.
Catalogue: ht-def-g-space-genuine-equivariant-space. -/
theorem vertex_injective (G : Type u) [Group G] (H K : Subgroup G)
    (h : OrbitCategory.vertex H = OrbitCategory.vertex K) : H = K := by
  have := congrArg (fun v => (AsSmall.down.obj (nerveEquiv v)).subgroup) h
  simp only [OrbitCategory.vertex, Equiv.apply_symm_apply] at this
  exact this

/-- Restricting to a full subcategory `P ⊆ Orbit(G)` and evaluating at `S ∈ P` gives `Y^H`,
`S = H\G`. For `P = Orbit(G)^ab` this is the diagram `R X` that the orbispace quotient extends.
Catalogue: ht-not-fixed-points-y-h-of-a-g-space. -/
theorem restrict_comp_evalAt (G : Type u) [Group G] (P : ObjectProperty (OrbitCategory G))
    (S : P.FullSubcategory) :
    gSpaces.restrict G P ≫
        evalAt kanComplexNerve.{u} (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj S))) =
      gSpaces.fixedPoints G S.obj.subgroup := by
  rw [gSpaces.restrict, pre_comp_evalAt]
  rfl

/-- Degenerate case: the constant `G`-space at `K` has `Y^H = K` for every `H`.
Catalogue: ht-not-fixed-points-y-h-of-a-g-space. -/
theorem fixedPoints_const (G : Type u) [Group G] (K : kanComplexNerve.{u} _⦋0⦌) (H : Subgroup G) :
    (constGSpace G K).fixedPoints H = K := by
  change (constDiagram _ kanComplexNerve.{u} ≫
    evalAt kanComplexNerve.{u} (opObjEquiv.symm (OrbitCategory.vertex H))).app _ K = K
  rw [constDiagram_comp_evalAt]
  rfl

/-- The forgetful functor `S^G ⟶ S` (restriction to `BG`, then evaluation) is `Y ↦ Y^{e}`,
evaluation at the free orbit `G = {e}\G`.
Catalogue: ht-con-forgetful-functor-from-g-spaces-to-spaces-notation-x-hg-x-hg. -/
theorem forget_eq_fixedPoints_bot (G : Type u) [Group G] :
    gSpaces.forget G = gSpaces.fixedPoints G ⊥ :=
  restrict_comp_evalAt G _ _

/-- The underlying space of the constant `G`-space at `K` is `K`.
Catalogue: ht-con-forgetful-functor-from-g-spaces-to-spaces-notation-x-hg-x-hg. -/
theorem forget_const (G : Type u) [Group G] (K : kanComplexNerve.{u} _⦋0⦌) :
    (gSpaces.forget G).app _ (constGSpace G K) = K := by
  rw [forget_eq_fixedPoints_bot]
  exact fixedPoints_const G K ⊥

/-- Test (trivial group, `S^G ≃ S`): for trivial `G` every fixed-point space `Y^H` is the
underlying space of `Y`.
Catalogue: ht-def-g-space-genuine-equivariant-space. -/
theorem fixedPoints_eq_forget_of_subsingleton (G : Type u) [Group G] [Subsingleton G]
    (Y : GSpace G) (H : Subgroup G) : Y.fixedPoints H = (gSpaces.forget G).app _ Y := by
  rw [Subgroup.eq_bot_of_subsingleton H, forget_eq_fixedPoints_bot]
  rfl

/-- Non-instance: for nontrivial `G` acting on itself, `Hom_G(G/G, G) = G^G = ∅`.
Catalogue: ht-con-singular-g-space-functor-sing-g-x-of-a-topological-g-space. -/
theorem isEmpty_equivariantMaps_top (G : Type u) [Group G] [Nontrivial G] [TopologicalSpace G]
    [ContinuousConstSMul G G] :
    IsEmpty ((OrbitCategory.equivariantMaps G G).obj (Opposite.op (OrbitCategory.of ⊤))) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h2 : φ.1 (QuotientGroup.mk 1) = g • φ.1 (QuotientGroup.mk 1) :=
    (congrArg φ.1 (@Subsingleton.elim _ QuotientGroup.subsingleton_quotient_top _ _)).trans
      (φ.2 g (QuotientGroup.mk 1))
  exact hg (mul_eq_right.1 (by simpa only [smul_eq_mul] using h2.symm))

/-- Into the point `G/G`, `Hom_G(G/H, G/G)` is inhabited for every `H`.
Catalogue: ht-con-singular-g-space-functor-sing-g-x-of-a-topological-g-space. -/
theorem nonempty_equivariantMaps_point (G : Type u) [Group G] (H : Subgroup G)
    [TopologicalSpace (G ⧸ (⊤ : Subgroup G))] [ContinuousConstSMul G (G ⧸ (⊤ : Subgroup G))] :
    Nonempty ((OrbitCategory.equivariantMaps G (G ⧸ (⊤ : Subgroup G))).obj
      (Opposite.op (OrbitCategory.of H))) :=
  ⟨⟨fun _ => QuotientGroup.mk 1, fun _ _ =>
    @Subsingleton.elim _ QuotientGroup.subsingleton_quotient_top _ _⟩⟩

/-- Every orbit `H\G` is a finite `G`-space, not only the free one.
Catalogue: ht-def-finite-g-space. -/
theorem isFinite_orbit (G : Type u) [Group G]
    (Y : YonedaEmbedding.{u} (nerve (AsSmall.{u + 1} (OrbitCategory G)))) (H : Subgroup G) :
    GSpace.IsFinite Y (Y.yo.app _ (OrbitCategory.vertex H)) :=
  GSpace.IsFinite.orbit H

/-- Degenerate case: a colimit of the empty diagram (an initial `G`-space) is finite.
Catalogue: ht-def-finite-g-space. -/
theorem isFinite_of_empty (G : Type u) [Group G]
    (Y : YonedaEmbedding.{u} (nerve (AsSmall.{u + 1} (OrbitCategory G))))
    (p : ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}) ⟶ gSpaces G)
    (c : (coconeSpace p) _⦋0⦌) (hc : IsColimitCocone c) : GSpace.IsFinite Y (coconeApex c) :=
  GSpace.IsFinite.colimit p c (fun k => by
    have := k.2
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at this) hc

/-- For a commutative group every orbit lies in `Orbit(G)^ab`.
Catalogue: ht-def-abelian-orbit-category-orbit-g-ab. -/
theorem isAbelian_of_comm (G : Type u) [CommGroup G] (H : Subgroup G) :
    OrbitCategory.isAbelian G (OrbitCategory.of H) :=
  ⟨⟨fun a b => Subtype.ext (mul_comm (a : G) b)⟩⟩

/-- The free orbit `G = {e}\G` lies in `Orbit(G)^ab` for every `G`.
Catalogue: ht-def-abelian-orbit-category-orbit-g-ab. -/
theorem isAbelian_bot (G : Type u) [Group G] : OrbitCategory.isAbelian G (OrbitCategory.of ⊥) :=
  ⟨⟨fun a b => Subtype.ext (by simp [Subgroup.mem_bot.1 a.2, Subgroup.mem_bot.1 b.2])⟩⟩

/-- Non-instance: the point `S₃/S₃` is not in `Orbit(S₃)^ab` (`S₃` is normal in itself but not
abelian).
Catalogue: ht-def-abelian-orbit-category-orbit-g-ab. -/
theorem not_isAbelian_top_perm : ¬ OrbitCategory.isAbelian S₃ (OrbitCategory.of ⊤) := by
  intro h
  have h' := congrArg Subtype.val (h.is_comm.comm ⟨Equiv.swap (0 : Fin 3) 1, trivial⟩
    ⟨Equiv.swap (1 : Fin 3) 2, trivial⟩)
  have h0 := congrArg (fun p : S₃ => p 0) h'
  revert h0
  decide

/-- The constant `G`-space at `∅` lies in `S^G_ab`, for every `G`.
Catalogue: ht-def-g-spaces-with-abelian-isotropy-s-g-ab. -/
theorem const_empty_mem (G : Type) [Group G] :
    constGSpace G emptySpace ∈ (gSpacesAbelianIsotropy G).obj (Opposite.op ⦋0⦌) := by
  rw [gSpacesAbelianIsotropy, mem_fullSubcomplex_iff]
  intro H _
  rw [fixedPoints_const]
  exact ⟨fun x => by
    have := x.2
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at this⟩

/-- Non-instance: the constant `S₃`-space at the point is not in `S^{S₃}_ab`, since its
`S₃`-fixed points are the point.
Catalogue: ht-def-g-spaces-with-abelian-isotropy-s-g-ab. -/
theorem const_point_not_mem :
    constGSpace S₃ finiteAbelianClassifyingSpaces.point.1 ∉
      (gSpacesAbelianIsotropy S₃).obj (Opposite.op ⦋0⦌) := by
  rw [gSpacesAbelianIsotropy, mem_fullSubcomplex_iff]
  intro h
  have := h ⊤ not_isAbelian_top_perm
  rw [fixedPoints_const] at this
  exact this.false (stdSimplex.obj₀Equiv.symm 0)

/-- For a commutative group every `G`-space has abelian isotropy.
Catalogue: ht-def-g-spaces-with-abelian-isotropy-s-g-ab. -/
theorem mem_of_comm (G : Type u) [CommGroup G] (Y : GSpace G) :
    Y ∈ (gSpacesAbelianIsotropy G).obj (Opposite.op ⦋0⦌) := by
  rw [gSpacesAbelianIsotropy, mem_fullSubcomplex_iff]
  exact fun H hH => (hH (isAbelian_of_comm G H)).elim

/-- Evaluation at a vertex is natural in the target. -/
private theorem map_comp_evalAt {K C D : SSet.{u}} (t : C ⟶ D) (k : K _⦋0⦌) :
    (ihom K).map t ≫ evalAt D k = evalAt C k ≫ t := by
  have h : lift (const k) ((ihom K).map t) = lift (const k) (𝟙 _) ≫ K ◁ (ihom K).map t := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [evalAt, evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, h,
    Category.assoc, ihom.ev_naturality, Category.assoc]

/-- On morphisms, `Q` is read off the family of colimit cocones: at `1` and at the free orbit
`b = {e}\G` of `N(BG)ᵒᵖ`, the family is `Q` itself. So `Q(f)` for `f : S ⟶ S'` in `Orbit(G)^ab`
is determined by the cocones, and a `Q'` agreeing with `Q` on objects only is excluded.
Catalogue: ht-con-orbispace-quotient. -/
theorem quotientMap_eq_cocones_evalAt (G : Type u) [Group G] [Finite G]
    {Y : YonedaEmbedding.{u} (nerve (AsSmall.{u + 1} (OrbitCategory G)))} {X : GSpace G}
    (q : X.OrbispaceQuotient Y) :
    q.quotientMap ≫ Subcomplex.ι _ ≫ kanComplexNerve.toEHomStdSimplexZero =
      q.cocones ≫ (ihom _).map (kanComplexNerve.evVertex 1) ≫ evalAt _
        (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj ⟨OrbitCategory.of ⊥, rfl⟩))) := by
  rw [← Category.assoc q.cocones, q.cocones_one, ← whiskerLeft_snd, curry_natural_left]
  simp only [Category.assoc]
  rw [show curry (snd _ _) = constDiagram _ _ from rfl, constDiagram_comp_evalAt,
    Category.comp_id]

/-- The morphism law: for every morphism `f : S ⟶ S'` of `Orbit(G)^ab`, `Q(f)` is the map on
homotopy orbits induced by `y(f)|_{BG}`. There are colimit cocones `c`, `c'` of `y(S)|_{BG}` and
`y(S')|_{BG}` with apexes `Q(S)`, `Q(S')`, and an edge `c ⟶ c'` of `Fun(N(BG)ᵒᵖ, Fun(Δ¹, S))` whose
source end is `y(f)|_{BG}` and whose target end is the constant diagram at `Q(f)`.
Catalogue: ht-con-orbispace-quotient. -/
theorem exists_isHomotopyOrbits_edge (G : Type u) [Group G] [Finite G]
    {Y : YonedaEmbedding.{u} (nerve (AsSmall.{u + 1} (OrbitCategory G)))} {X : GSpace G}
    (q : X.OrbispaceQuotient Y) {S S' : AbelianOrbitCategory G}
    (f : Edge (nerveEquiv.symm (AsSmall.up.obj S)) (nerveEquiv.symm (AsSmall.up.obj S'))) :
    ∃ c c', GSpace.IsHomotopyOrbits (Y.yo.app _ (OrbitCategory.vertex S.obj.subgroup)) c ∧
      GSpace.IsHomotopyOrbits (Y.yo.app _ (OrbitCategory.vertex S'.obj.subgroup)) c' ∧
      coconeApex c = (q.quotientMap ≫ Subcomplex.ι _).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj S)) ∧
      coconeApex c' = (q.quotientMap ≫ Subcomplex.ι _).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj S')) ∧
      ∃ ε : Edge ((pullback.fst (lift ((ihom _).map (kanComplexNerve.evVertex 0))
          ((ihom _).map (kanComplexNerve.evVertex 1))) _).app (Opposite.op ⦋0⦌) c)
          ((pullback.fst (lift ((ihom _).map (kanComplexNerve.evVertex 0))
            ((ihom _).map (kanComplexNerve.evVertex 1))) _).app (Opposite.op ⦋0⦌) c'),
        ((ihom _).map (kanComplexNerve.evVertex 0)).app (Opposite.op ⦋1⦌) ε.edge =
          (nerveMap (AsSmall.down ⋙ (OrbitCategory.isAbelian G).ι ⋙ AsSmall.up) ≫ Y.yo ≫
            gSpaces.restrict G (OrbitCategory.freeOrbit G) ≫
              (ihom _).map kanComplexNerve.toEHomStdSimplexZero).app (Opposite.op ⦋1⦌) f.edge ∧
        ((ihom _).map (kanComplexNerve.evVertex 1)).app (Opposite.op ⦋1⦌) ε.edge =
          (q.quotientMap ≫ Subcomplex.ι _ ≫
            curry (snd _ _ ≫ kanComplexNerve.toEHomStdSimplexZero)).app (Opposite.op ⦋1⦌)
              f.edge := by
  obtain ⟨c, hc, hac, hlc⟩ := q.quotientMap_obj S
  obtain ⟨c', hc', hac', hlc'⟩ := q.quotientMap_obj S'
  refine ⟨c, c', hc, hc', hac, hac', ⟨(f.map q.cocones).edge,
    (f.map q.cocones).src_eq.trans hlc.symm, (f.map q.cocones).tgt_eq.trans hlc'.symm⟩, ?_, ?_⟩
  · exact congrArg (fun φ => φ.app (Opposite.op ⦋1⦌) f.edge) q.cocones_zero
  · exact congrArg (fun φ => φ.app (Opposite.op ⦋1⦌) f.edge) q.cocones_one

end SSet.GSpaceSanity
