import Canon.FactorizationHomology.MfldOperad
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesFibration

/-!
# Invariants of manifolds as maps out of the ∞-operad of manifolds

A functor from the category of finite families of manifolds to an ordinary category that does
not see the topology of the spaces of morphisms gives a map from `MfldOp n` to the nerve of that
category.  The structure map of `MfldOp n` is of this kind, and so is the map to the symmetric
monoidal ∞-category of truth values given by a property of manifolds that is inherited along
embeddings, such as being non-empty.

## Main definitions and results

* `FactorizationHomology.MfldOp.toNerve`: the map to a nerve given by a functor on families that
  is constant on the edges of the spaces of morphisms.
* `FactorizationHomology.MfldOp.Fam.nonempty_hom_of_index`: a morphism of families restricts to
  embeddings between members.
* `FactorizationHomology.MfldOp.ofInvariant P hP`: the map `MfldOp n ⟶ nerve PropFam` of a
  property `P` of manifolds inherited along embeddings, sending `(M_i)` to `(P M_i)`.
* `FactorizationHomology.exists_isColimitCocone_ofInvariant_iff`,
  `FactorizationHomology.exists_isColimitCocone_comp_ofInvariant_iff`: this map sends a cocone
  of manifolds to a colimit cocone exactly when `P` holds for the vertex only if it holds for
  some member of the diagram.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Topology InfinityCat
  EnrichedCategory

namespace FactorizationHomology

namespace MfldOp

variable {n : ℕ} {D : Type (u + 1)} [Category.{0} D]

/-- The map from `MfldOp n` to the nerve of a category `D` given by a functor from finite
families of manifolds to `D` that is constant on the edges of the spaces of morphisms. -/
noncomputable def toNerve {G : MfldOp.Fam.{u} n ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G) :
    MfldOp.{u} n ⟶ nerve D where
  app d := ↾fun S => CoherentNerve.toNerveApp hG d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality hG g.unop S

/-- The structure map of `MfldOp n` is the map given by the functor that sends a family to its
index set. -/
theorem toNerve_indexFunctor :
    toNerve (MfldOp.Fam.isConstantOnEdges_indexFunctor.{u} n) = proj n :=
  rfl

end MfldOp

namespace MfldOp.Fam

variable {n : ℕ}

/-- The inclusion of a member of a family in the pointed disjoint union. -/
def memberMap (X : MfldOp.Fam.{u} n) (a : Fin X.1) : (X.2 a : Type u) → X.pointed :=
  fun x => Sum.inl ⟨a, x⟩

theorem isEmbedding_memberMap (X : MfldOp.Fam.{u} n) (a : Fin X.1) :
    IsEmbedding (X.memberMap a) :=
  IsEmbedding.inl.comp IsEmbedding.sigmaMk

theorem exists_memberMap_eq {Y : MfldOp.Fam.{u} n} {b : Fin Y.1} {y : Y.pointed}
    (hy : Y.indexPt y = some b) : ∃ z, Y.memberMap b z = y := by
  rcases y with ⟨b', z⟩ | y
  · obtain rfl : b' = b := Option.some_injective _ hy
    exact ⟨z, rfl⟩
  · nomatch hy

/-- A morphism of families whose index map sends `a` to `b` restricts to an embedding of the
member `M a` in the member `N b`. -/
theorem nonempty_hom_of_index {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) {a : Fin X.1} {b : Fin Y.1}
    (h : f.1.1 a = some b) : Nonempty (X.2 a ⟶ Y.2 b) := by
  have hex : ∀ x : X.2 a, ∃ z, Y.memberMap b z = f.1.2 (X.memberMap a x) := fun x =>
    exists_memberMap_eq ((f.2.1 _).trans h)
  choose ψ hψ using hex
  have hcomp : Y.memberMap b ∘ ψ = f.1.2 ∘ X.memberMap a := funext hψ
  have hcont : Continuous ψ := by
    rw [(isEmbedding_memberMap Y b).continuous_iff, hcomp]
    exact f.1.2.continuous.comp (isEmbedding_memberMap X a).continuous
  have hmem : ∀ x : X.2 a, X.memberMap a x ∈
      f.1.2 ⁻¹' Set.range (Sum.inl : Y.total → Y.pointed) := fun x =>
    ⟨⟨b, ψ x⟩, hψ x⟩
  have hemb : IsEmbedding (f.1.2 ∘ X.memberMap a) :=
    (IsEmbedding.subtypeVal.comp f.2.2).comp ((isEmbedding_memberMap X a).codRestrict _ hmem)
  exact ⟨⟨⟨ψ, hcont⟩, IsEmbedding.of_comp hcont (isEmbedding_memberMap Y b).continuous
    (hcomp ▸ hemb)⟩⟩

end MfldOp.Fam

section Invariant

variable {n : ℕ} (P : Mfld.{u} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)

/-- The functor from finite families of manifolds to finite families of propositions given by
a property of manifolds that is inherited along embeddings: it sends `(M_i)` to `(P M_i)`. -/
def MfldOp.Fam.invariantFunctor : MfldOp.Fam.{u} n ⥤ PropFam.{u + 1} where
  obj X := PropFam.of fun i => P (X.2 i)
  map f := ⟨f.1.1, fun _ _ hab ha =>
    (MfldOp.Fam.nonempty_hom_of_index f hab).elim fun g => hP g ha⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem MfldOp.Fam.isConstantOnEdges_invariantFunctor :
    CoherentNerve.IsConstantOnEdges (MfldOp.Fam.invariantFunctor P hP) := fun _ _ e =>
  PropFam.index_map_injective (MfldOp.Fam.isConstantOnEdges_indexFunctor n e)

/-- The map from `MfldOp n` to the symmetric monoidal ∞-category of truth values given by a
property of manifolds that is inherited along embeddings. -/
noncomputable def MfldOp.ofInvariant : MfldOp.{u} n ⟶ nerve PropFam.{u + 1} :=
  MfldOp.toNerve (MfldOp.Fam.isConstantOnEdges_invariantFunctor P hP)

theorem MfldOp.ofInvariant_comp_proj :
    MfldOp.ofInvariant P hP ≫ PropFam.proj = MfldOp.proj n :=
  rfl

/-- On a chain of embeddings of manifolds, the map of an invariant is the chain of one-member
families of propositions `(P M)`. -/
theorem MfldOp.ofInvariant_app_ofNerve (d : SimplexCategoryᵒᵖ)
    (x : (nerve (Mfld.{u} n)).obj d) :
    (MfldOp.ofInvariant P hP).app d ((MfldOp.ofNerve n).app d x) =
      x ⋙ MfldOp.Fam.single n ⋙ MfldOp.Fam.invariantFunctor P hP := by
  change CoherentNerve.toNerveApp (MfldOp.Fam.isConstantOnEdges_invariantFunctor P hP) d.unop.len
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ (x ⋙ MfldOp.Fam.single n))) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor]
  rfl

end Invariant

section Colimit

variable {n : ℕ} (P : Mfld.{u} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)
  {J : Type (u + 1)} [Category.{u} J] {G : J ⥤ Mfld.{u} n} (c : Limits.Cocone G)

/-- The value of the map of an invariant on a diagram of manifolds, over the vertex `0` of a
cocone: at `j` it is the value of the invariant on the manifold `G j`. -/
theorem val_ι₀_app_of_comp_eq
    (h : nerve J ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
    (he : h ≫ (underlying PropFam.proj.{u + 1}).ι =
      nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.ofInvariant P hP)
    (k : (nerve J) _⦋0⦌) :
    PropFam.val ((ι₀ ≫ h).app _ k) ↔ P (G.obj (nerveEquiv k)) := by
  have h1 : ((ι₀ ≫ h).app _ k).1 = (MfldOp.ofInvariant P hP).app _
      ((MfldOp.ofNerve n).app _ ((nerveMap G).app _ k)) := by
    have := congrArg (fun φ => φ.app (op ⦋0⦌) k) (congrArg (fun φ => ι₀ ≫ φ) he)
    simp only [ι₀_nerveCocone_assoc] at this
    exact this
  unfold PropFam.val
  rw [h1, MfldOp.ofInvariant_app_ofNerve]
  exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨(0 : Fin 1), hx⟩⟩

/-- The value of the map of an invariant on a cocone of manifolds, over the vertex `1`: it is
the value of the invariant on the vertex of the cocone. -/
theorem val_ι₁_app_of_comp_eq
    (h : nerve J ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
    (he : h ≫ (underlying PropFam.proj.{u + 1}).ι =
      nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.ofInvariant P hP)
    (k : (nerve J) _⦋0⦌) :
    PropFam.val ((ι₁ ≫ h).app _ k) ↔ P c.pt := by
  have h1 : ((ι₁ ≫ h).app _ k).1 = (MfldOp.ofInvariant P hP).app _
      ((MfldOp.ofNerve n).app (op ⦋0⦌)
        (nerveEquiv.symm c.pt : (nerve (Mfld.{u} n)) _⦋0⦌)) := by
    have := congrArg (fun φ => φ.app (op ⦋0⦌) k) (congrArg (fun φ => ι₁ ≫ φ) he)
    simp only [ι₁_nerveCocone_assoc] at this
    exact this
  unfold PropFam.val
  rw [h1, MfldOp.ofInvariant_app_ofNerve P hP (op ⦋0⦌) (nerveEquiv.symm c.pt)]
  exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨(0 : Fin 1), hx⟩⟩

/-- The map of an invariant `P` sends a cocone of manifolds and embeddings, over a non-empty
diagram `G`, to a colimit cocone of truth values exactly when the invariant holds for the
vertex of the cocone only if it holds for some member of the diagram. -/
theorem exists_isColimitCocone_ofInvariant_iff (j₀ : J) :
    (∃ (h : nerve J ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{u + 1}).ι =
        nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.ofInvariant P hP ∧ IsColimitCocone h x) ↔
      (P c.pt → ∃ j, P (G.obj j)) := by
  let k₀ : (nerve J) _⦋0⦌ := nerveEquiv.symm j₀
  constructor
  · rintro ⟨h, x, he, hcol⟩ hM
    obtain ⟨hx, hsup⟩ := (PropFam.isColimitCocone_iff h x).1 hcol
    have hvx : PropFam.val x := by
      have := (val_ι₁_app_of_comp_eq P hP c h he k₀).2 hM
      rwa [hx, const_app_vertex] at this
    obtain ⟨k, hk⟩ := hsup hvx
    exact ⟨nerveEquiv k, (val_ι₀_app_of_comp_eq P hP c h he k).1 hk⟩
  · intro hex
    have hR : (nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.ofInvariant P hP) ≫
        PropFam.proj = SSet.const (NFin.pt 1) := by
      rw [Category.assoc, Category.assoc, MfldOp.ofInvariant_comp_proj,
        MfldOp.ofNerve_comp_proj, comp_const]
    let h := Subcomplex.lift _ (range_le_fibre _ _ _ hR)
    have he : h ≫ (underlying PropFam.proj.{u + 1}).ι = _ := Subcomplex.lift_ι _ _
    refine ⟨h, (ι₁ ≫ h).app _ k₀, he,
      (PropFam.isColimitCocone_iff h _).2 ⟨?_, fun hv => ?_⟩⟩
    · refine PropFam.hom_ext fun k => ?_
      rw [const_app_vertex]
      exact (val_ι₁_app_of_comp_eq P hP c h he k).trans
        (val_ι₁_app_of_comp_eq P hP c h he k₀).symm
    · obtain ⟨j, hj⟩ := hex ((val_ι₁_app_of_comp_eq P hP c h he k₀).1 hv)
      exact ⟨nerveEquiv.symm j, (val_ι₀_app_of_comp_eq P hP c h he _).2 hj⟩

end Colimit

section Vertices

variable {n : ℕ}

/-- In the thickening of a one-element order there is only one path from the element to
itself. -/
theorem _root_.CoherentNerve.path_eq_id
    (p : (SimplicialThickening.mk (ULift.up.{v} (0 : Fin 1))) ⟶
      (SimplicialThickening.mk (ULift.up.{v} (0 : Fin 1)))) : p = 𝟙 _ := by
  apply SimplicialThickening.hom_ext
  intro t
  obtain ⟨t⟩ := t
  obtain rfl : t = 0 := Subsingleton.elim _ _
  exact ⟨fun _ => rfl, fun _ => p.left⟩

/-- A vertex of the homotopy coherent nerve of a simplicial category is determined by its
object. -/
theorem _root_.CoherentNerve.vertex_ext {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {F G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C}
    (h : F.obj ⟨⟨0⟩⟩ = G.obj ⟨⟨0⟩⟩) : F = G := by
  have hobj : ∀ i, F.obj i = G.obj i := fun i => by
    obtain ⟨⟨i⟩⟩ := i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h
  obtain ⟨Fo, Fm, Fid, Fc⟩ := F
  obtain ⟨Go, Gm, Gid, Gc⟩ := G
  obtain rfl : Fo = Go := funext hobj
  have hm : Fm = Gm := by
    funext i j
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    ext d σ
    have hσ : σ = (eId SSet
        (SimplicialThickening.mk (ULift.up.{v} (0 : Fin 1)))).app d PUnit.unit := by
      change σ = (Functor.const _).obj (𝟙 _)
      refine CategoryTheory.Functor.ext (fun k => CoherentNerve.path_eq_id _) (fun k l f => ?_)
      apply InducedCategory.hom_ext
      exact Subsingleton.elim _ _
    rw [hσ]
    have h1 := congrArg (fun φ => φ.app d PUnit.unit) (Fid ⟨⟨0⟩⟩)
    have h2 := congrArg (fun φ => φ.app d PUnit.unit) (Gid ⟨⟨0⟩⟩)
    exact h1.trans h2.symm
  subst hm
  rfl

/-- Every vertex of `MfldOp n` is the image of its family, a vertex of the nerve of the
ordinary category of families. -/
theorem MfldOp.ofNerve_app_family (v : (MfldOp.{u} n) _⦋0⦌) :
    (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋0⦌)
      (nerveEquiv.symm (MfldOp.family v)) = v :=
  CoherentNerve.vertex_ext rfl

/-- The source of the edge of a morphism of families. -/
theorem MfldOp.δ_one_ofNerve_app_mk₁ {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) :
    (MfldOp.{u} n).δ 1
        ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋0⦌) (nerveEquiv.symm X) := by
  have h := SSet.δ_naturality_apply (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)) (1 : Fin 2)
    (ComposableArrows.mk₁ f)
  exact h.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The target of the edge of a morphism of families. -/
theorem MfldOp.δ_zero_ofNerve_app_mk₁ {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) :
    (MfldOp.{u} n).δ 0
        ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋0⦌) (nerveEquiv.symm Y) := by
  have h := SSet.δ_naturality_apply (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)) (0 : Fin 2)
    (ComposableArrows.mk₁ f)
  exact h.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

variable (P : Mfld.{u} n → Prop) (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)

/-- The map of an invariant sends the vertex of a family `(M_i)` to the family `(P M_i)`. -/
theorem MfldOp.ofInvariant_app_vertex (X : MfldOp.Fam.{u} n) :
    (MfldOp.ofInvariant P hP).app _
        ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋0⦌) (nerveEquiv.symm X)) =
      nerveEquiv.symm ((MfldOp.Fam.invariantFunctor P hP).obj X) := by
  change CoherentNerve.toNerveApp (MfldOp.Fam.isConstantOnEdges_invariantFunctor P hP) 0
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ nerveEquiv.symm X)) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor]
  exact ComposableArrows.ext₀ rfl

/-- The map of an invariant sends the vertex of a manifold `M` to the one-member family
`(P M)`. -/
theorem MfldOp.ofInvariant_app_pt (M : Mfld.{u} n) :
    (MfldOp.ofInvariant P hP).app _ (MfldOp.pt M) =
      nerveEquiv.symm (PropFam.of fun _ : Fin 1 => P M) :=
  (congrArg ((MfldOp.ofInvariant P hP).app _) (MfldOp.ofNerve_app_family (MfldOp.pt M)).symm).trans
    (MfldOp.ofInvariant_app_vertex P hP _)

/-- The map of an invariant sends the edge of a morphism of families to the edge of the
morphism of families of propositions with the same index map. -/
theorem MfldOp.ofInvariant_app_edge {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) :
    (MfldOp.ofInvariant P hP).app _
        ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((MfldOp.Fam.invariantFunctor P hP).map f) := by
  change CoherentNerve.toNerveApp (MfldOp.Fam.isConstantOnEdges_invariantFunctor P hP) 1
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ ComposableArrows.mk₁ f)) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor, CoherentNerve.mk₁_comp]

end Vertices

section TruthValues

variable {n : ℕ} (P : Mfld.{u} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)

/-- The truth value of the image of a vertex of `MfldOp n` under the map of an invariant `P`:
some member of the family of the vertex has the property `P`. -/
theorem val_ofInvariant_app (v : (MfldOp.{u} n) _⦋0⦌)
    (hv : (MfldOp.ofInvariant P hP).app _ v ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌)) :
    PropFam.val ⟨(MfldOp.ofInvariant P hP).app _ v, hv⟩ ↔ ∃ i, P ((MfldOp.family v).2 i) := by
  have h : (MfldOp.ofInvariant P hP).app _ v =
      nerveEquiv.symm ((MfldOp.Fam.invariantFunctor P hP).obj (MfldOp.family v)) :=
    (congrArg ((MfldOp.ofInvariant P hP).app _) (MfldOp.ofNerve_app_family v).symm).trans
      (MfldOp.ofInvariant_app_vertex P hP _)
  unfold PropFam.val
  simp only [h]
  rfl

/-- Colimits of diagrams of truth values of an invariant `P`: for a diagram `d` of vertices of
`MfldOp n`, a vertex `x` of the symmetric monoidal ∞-category of truth values is the vertex of
a colimit cocone, in the underlying ∞-category, on the diagram `d` followed by the map of `P`
exactly when `x` is a truth value, which holds if and only if some member of a family of the
diagram has the property `P`. -/
theorem exists_isColimitCocone_comp_ofInvariant_iff {K : SSet.{u + 1}} (d : K ⟶ MfldOp.{u} n)
    (hd : d ≫ MfldOp.proj n = const (NFin.pt 1)) (x : (nerve PropFam.{u + 1}) _⦋0⦌) :
    (∃ (h : K ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x' : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      ι₀ ≫ h ≫ (underlying PropFam.proj.{u + 1}).ι = d ≫ MfldOp.ofInvariant P hP ∧ x'.1 = x ∧
        IsColimitCocone h x') ↔
      ∃ hx : x ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌),
        (PropFam.val ⟨x, hx⟩ ↔ ∃ (k : K _⦋0⦌) (i : _), P ((MfldOp.family (d.app _ k)).2 i)) := by
  have hR : (d ≫ MfldOp.ofInvariant P hP) ≫ PropFam.proj = const (NFin.pt 1) := by
    rw [Category.assoc, MfldOp.ofInvariant_comp_proj, hd]
  let D : K ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hR)
  have hD : D ≫ (underlying PropFam.proj.{u + 1}).ι = d ≫ MfldOp.ofInvariant P hP :=
    Subcomplex.lift_ι _ _
  have hval : ∀ k : K _⦋0⦌, PropFam.val (D.app _ k) ↔
      ∃ i, P ((MfldOp.family (d.app _ k)).2 i) := fun k =>
    val_ofInvariant_app P hP (d.app _ k) (D.app _ k).2
  constructor
  · rintro ⟨h, x', he, rfl, hcol⟩
    have h₀ : ι₀ ≫ h = D := by
      rw [← cancel_mono (underlying PropFam.proj.{u + 1}).ι, Category.assoc, he, hD]
    refine ⟨x'.2, ((PropFam.exists_isColimitCocone_iff D x').1 ⟨h, h₀, hcol⟩).trans ?_⟩
    exact exists_congr hval
  · rintro ⟨hx, hiff⟩
    obtain ⟨h, h₀, hcol⟩ := (PropFam.exists_isColimitCocone_iff D ⟨x, hx⟩).2
      (hiff.trans (exists_congr fun k => (hval k).symm))
    exact ⟨h, ⟨x, hx⟩, by rw [← Category.assoc, h₀, hD], rfl, hcol⟩

include hP in
/-- An invariant is inherited along the edges of the ∞-category of manifolds: if a member of
the family at the source of an edge over the identity of `⟨1⟩` has the property `P`, then so
does a member of the family at its target. -/
theorem exists_family_of_edge (e : (MfldOp.{u} n) _⦋1⦌)
    (he : e ∈ (underlying (MfldOp.proj.{u} n)).obj (op ⦋1⦌)) :
    (∃ i, P ((MfldOp.family ((MfldOp.{u} n).δ 1 e)).2 i)) →
      ∃ i, P ((MfldOp.family ((MfldOp.{u} n).δ 0 e)).2 i) := by
  have he' : (MfldOp.ofInvariant P hP).app _ e ∈
      (underlying PropFam.proj.{u + 1}).obj (op ⦋1⦌) := he
  have hmono := PropFam.val_mono ⟨_, he'⟩
  have h1 : ((underlying PropFam.proj.{u + 1} : SSet.{u + 1}).δ 1
      ⟨(MfldOp.ofInvariant P hP).app _ e, he'⟩).1 =
      (MfldOp.ofInvariant P hP).app _ ((MfldOp.{u} n).δ 1 e) :=
    (SSet.δ_naturality_apply (MfldOp.ofInvariant P hP) (1 : Fin 2) e).symm
  have h0 : ((underlying PropFam.proj.{u + 1} : SSet.{u + 1}).δ 0
      ⟨(MfldOp.ofInvariant P hP).app _ e, he'⟩).1 =
      (MfldOp.ofInvariant P hP).app _ ((MfldOp.{u} n).δ 0 e) :=
    (SSet.δ_naturality_apply (MfldOp.ofInvariant P hP) (0 : Fin 2) e).symm
  intro h
  refine (val_ofInvariant_app P hP _ (h0 ▸ Subtype.property _)).1 ?_
  have h' := hmono ((iff_of_eq (congrArg PropFam.val (Subtype.ext h1))).2
    ((val_ofInvariant_app P hP _ (h1 ▸ Subtype.property _)).2 h))
  exact (iff_of_eq (congrArg PropFam.val (Subtype.ext h0))).1 h'

end TruthValues

end FactorizationHomology
