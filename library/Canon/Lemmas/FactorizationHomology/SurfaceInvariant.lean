/-
Invariants of surfaces as maps to truth values, and their colimits over the disks in a surface.
-/
import Canon.FactorizationHomology.SurfaceDisks
import Canon.Lemmas.FactorizationHomology.OrthantBoundary
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Invariants of surfaces and their colimits over disks

A property `P` of framed or oriented surfaces that is inherited along morphisms gives a map
`Mfld2Op.ofInvariant P hP` from the ∞-category of surfaces to the symmetric monoidal
∞-category of truth values, where the tensor product and the colimits are disjunctions.  For
these maps the colimits over the disks in a surface, and the cocones that the maps make on
them, are computed: the colimit over the disks in `M` is the truth value of "some disjoint
union of model disks with the property `P` has a morphism to `M`".

## Main definitions and results

* `FactorizationHomology.Mfld2Op.ofInvariant P hP`: the map of an invariant.
* `FactorizationHomology.Surface.IsDiskUnion.of_isEmpty`, `….of_mem_models`: the empty surface
  and the model disks are disjoint unions of model disks.
* `FactorizationHomology.exists_isColimitCocone_coconeOver_iff`,
  `FactorizationHomology.exists_cocone_coconeOver`: the cocone that an invariant makes on the
  disks over a surface, and when it is a colimit cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable {s : Bool}

namespace Surface

/-- An empty surface is the disjoint union of no disks. -/
theorem IsDiskUnion.of_isEmpty (b : Bool) (M : Surface.{u} s) [IsEmpty M] :
    IsDiskUnion b M :=
  ⟨0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    Set.eq_univ_of_forall fun x => isEmptyElim x⟩

/-- A model disk of the kind `b` is a disjoint union of model disks: of itself. -/
theorem IsDiskUnion.of_mem_models {b : Bool} {σ : Finset (Fin 2)} (hσ : σ ∈ diskModels b) :
    IsDiskUnion b (disk.{u} s σ) :=
  ⟨1, fun _ => σ, fun _ => 𝟙 _, fun _ => hσ, fun _ => Hom.isStrict_id _,
    fun a a' h => absurd (Subsingleton.elim a a') h,
    Set.iUnion_eq_univ_iff.2 fun x => ⟨0, x, by rw [Hom.toContinuousMap_id]; rfl⟩⟩

/-- The empty open subset of a surface is an empty surface. -/
instance isEmpty_restrict_bot (M : Surface.{u} s) : IsEmpty (M.restrict ⊥) :=
  ⟨fun x => x.2⟩

/-- A model disk has a point, its origin. -/
instance nonempty_disk (σ : Finset (Fin 2)) : Nonempty (disk.{u} s σ) :=
  ⟨ModelDisk.up (⟨0, fun _ _ => le_rfl⟩ : Orthant σ)⟩

/-- A surface that receives a morphism from a surface with a boundary point has a boundary
point. -/
theorem exists_isBoundaryPoint_of_hom {M N : Surface.{u} s} (g : M ⟶ N)
    (h : ∃ x : M, M.corners.IsBoundaryPoint x) : ∃ y : N, N.corners.IsBoundaryPoint y :=
  h.elim fun x hx => ⟨Hom.toContinuousMap g x, (Hom.isBoundaryPoint_iff g x).2 hx⟩

/-- A disjoint union of copies of the plane has no boundary point. -/
theorem IsDiskUnion.not_isBoundaryPoint {M : Surface.{u} s} (h : IsDiskUnion false M) (x : M) :
    ¬ M.corners.IsBoundaryPoint x := by
  obtain ⟨k, σ, φ, hσ, -, -, hcover⟩ := h
  obtain ⟨a, y, rfl⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
  rw [Hom.isBoundaryPoint_iff]
  intro hy
  obtain ⟨i, hi, -⟩ := (ModelDisk.isBoundaryPoint_orthant_iff y).1 hy
  have h1 : σ a = ∅ := Finset.mem_singleton.1 (hσ a)
  rw [h1] at hi
  exact absurd hi (Finset.notMem_empty i)

end Surface

/-- Every object of the ∞-category of surfaces is the vertex of a surface. -/
theorem Mfld2Op.exists_eq_pt (m : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : Surface.{u} s, m.1 = Mfld2Op.pt M := by
  have h1 : (Mfld2Op.{u} s).2.app _ m.1 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 m.2
  have h2 : m.1 = OperadicNerve.vertex (OperadicNerve.family m.1) :=
    (OperadicNerve.vertex_family m.1).symm
  generalize OperadicNerve.family m.1 = X at h2
  obtain ⟨k, Y⟩ := X
  have h3 : NFin.pt.{u + 1} k = NFin.pt 1 :=
    (OperadicNerve.proj_app_vertex (U := Surface.forget.{u} s)
      (hC := Surface.continuous_comp.{u} s) ⟨k, Y⟩).symm.trans ((congrArg _ h2.symm).trans h1)
  obtain rfl : k = 1 := NFin.pt_injective h3
  refine ⟨Y 0, h2.trans ?_⟩
  have h4 : Y = fun _ => Y 0 := funext fun i => congrArg Y (Subsingleton.elim i 0)
  rw [h4]
  rfl

section Invariant

variable (P : Surface.{u} s → Prop) (hP : ∀ ⦃M N : Surface.{u} s⦄, (M ⟶ N) → P M → P N)

/-- The map from the ∞-category of surfaces to the symmetric monoidal ∞-category of truth
values given by a property of surfaces that is inherited along morphisms: it sends the family
`(M_i)` to the family `(P M_i)`. -/
noncomputable def Mfld2Op.ofInvariant : (Mfld2Op.{u} s).1 ⟶ nerve PropFam.{u + 1} :=
  OperadicNerve.ofInvariant P hP

/-- The map of an invariant lies over the nerve of pointed finite sets. -/
theorem Mfld2Op.ofInvariant_comp_proj :
    Mfld2Op.ofInvariant P hP ≫ PropFam.proj = (Mfld2Op s).2 :=
  rfl

/-- The map of an invariant sends the vertex of a surface `M` to the truth value `P M`. -/
theorem Mfld2Op.ofInvariant_app_pt (M : Surface.{u} s) :
    (Mfld2Op.ofInvariant P hP).app _ (Mfld2Op.pt M) =
      nerveEquiv.symm (PropFam.of fun _ : Fin 1 => P M) :=
  OperadicNerve.ofInvariant_app_pt P hP M

/-- The map of an invariant sends the edge of a morphism of families of surfaces to the edge
of the morphism of families of truth values with the same map of pointed finite sets. -/
theorem Mfld2Op.ofInvariant_app_edge
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (F : X ⟶ Y) :
    (Mfld2Op.ofInvariant P hP).app _ (OperadicNerve.edge F) =
      ComposableArrows.mk₁ ((OperadicNerve.Fam.invariantFunctor P hP).map F) :=
  OperadicNerve.ofInvariant_app_edge P hP F

/-- The restriction to disks of the map of an invariant is a disk algebra in truth values as
soon as the invariant of the target of a coCartesian edge of the disks holds only where the
invariant of a member of the source that is sent there holds. -/
theorem isDiskAlgebra_ofInvariant (b : Bool)
    (h : ∀ {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
      (F : X ⟶ Y) (hF : OperadicNerve.edge F ∈ (Disk2Op.{u} s b).obj (op ⦋1⦌)),
      IsCoCartesianEdge ((Disk2Op.{u} s b).ι ≫ (Mfld2Op.{u} s).2) ⟨OperadicNerve.edge F, hF⟩ →
        ∀ j, P (Y.2 j) → ∃ i, OperadicNerve.Fam.Hom.index F i = some j ∧ P (X.2 i)) :
    IsDiskAlgebra s b PropFam.proj.{u + 1} ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP) := by
  refine ⟨PropFam.isSymmetricMonoidal_proj, ?_, fun e he => ?_⟩
  · rw [Category.assoc, Mfld2Op.ofInvariant_comp_proj]
  · obtain ⟨e, he'⟩ := e
    obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
    change IsCoCartesianEdge PropFam.proj
      ((Mfld2Op.ofInvariant P hP).app _ (OperadicNerve.edge F))
    rw [Mfld2Op.ofInvariant_app_edge]
    exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => h F he' he j hj

/-- The invariant that no surface has gives a disk algebra in truth values: the zero
algebra. -/
theorem isDiskAlgebra_ofInvariant_false (s b : Bool) :
    IsDiskAlgebra s b PropFam.proj.{u + 1}
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  isDiskAlgebra_ofInvariant _ _ b fun _ _ _ _ h => h.elim

/-- The functor from the ∞-category of surfaces to truth values given by an invariant: the
map between the underlying ∞-categories that the map of the invariant gives. -/
noncomputable def Mfld2Op.underlyingOfInvariant :
    (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
      (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) :=
  underlyingMap (Mfld2Op.ofInvariant P hP) (Mfld2Op.ofInvariant_comp_proj P hP)

/-- The value at a surface `M` of the functor of an invariant `P` is the truth value of
`P M`. -/
theorem Mfld2Op.val_underlyingOfInvariant_app
    (m : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌) (M : Surface.{u} s)
    (hm : m.1 = Mfld2Op.pt M) :
    PropFam.val ((Mfld2Op.underlyingOfInvariant P hP).app _ m) ↔ P M := by
  obtain ⟨v, hv⟩ := m
  subst hm
  exact OperadicNerve.val_ofInvariant_app_pt P hP M _

/-- The functor of an invariant `Q` is, on the disks, the map of an invariant `P` as soon as
`Q` and `P` agree on the disjoint unions of model disks. -/
theorem preimage_ι_comp_underlyingOfInvariant (b : Bool) (Q : Surface.{u} s → Prop)
    (hQ : ∀ ⦃M N : Surface.{u} s⦄, (M ⟶ N) → Q M → Q N)
    (h : ∀ N : Surface.{u} s, N.IsDiskUnion b → (Q N ↔ P N)) :
    ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫
        Mfld2Op.underlyingOfInvariant Q hQ ≫ (underlying PropFam.proj.{u + 1}).ι =
      (Disk2Op.{u} s b).fromPreimage _ ≫ (Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP := by
  have h1 : ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫
      Mfld2Op.underlyingOfInvariant Q hQ =
        ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫
          Mfld2Op.underlyingOfInvariant P hP := by
    refine PropFam.hom_ext fun v => ?_
    obtain ⟨N, hN⟩ := Mfld2Op.exists_eq_pt v.1
    have hN' : N.IsDiskUnion b := by
      have h2 : Mfld2Op.pt N ∈ (Disk2Op.{u} s b).obj (op ⦋0⦌) := hN ▸ v.2
      exact (vertex_mem_fullSubcomplex_iff _).1 h2 (0 : Fin 1)
    change PropFam.val ((Mfld2Op.underlyingOfInvariant Q hQ).app _ v.1) ↔
      PropFam.val ((Mfld2Op.underlyingOfInvariant P hP).app _ v.1)
    rw [Mfld2Op.val_underlyingOfInvariant_app Q hQ v.1 N hN,
      Mfld2Op.val_underlyingOfInvariant_app P hP v.1 N hN]
    exact h N hN'
  rw [← Category.assoc, h1, Category.assoc]
  unfold Mfld2Op.underlyingOfInvariant
  rw [underlyingMap_ι, Subcomplex.fromPreimage_ι_assoc]

variable (b : Bool) (M : Surface.{u} s)
  (m : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌) (hm : m.1 = Mfld2Op.pt M)

include hm in
/-- A morphism to `M` from a disjoint union `N` of model disks gives an object of the disks
over `M` that projects to `N`. -/
theorem exists_vertex_disksOver_of_hom {N : Surface.{u} s} (hN : N.IsDiskUnion b) (g : N ⟶ M) :
    ∃ k : ((Disk2Op s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (Mfld2Op.{u} s).2).ι) : SSet.{u + 1}) _⦋0⦌,
      ((Disk2Op s b).fromPreimage _ ≫ (Disk2Op s b).ι).app _ k = Mfld2Op.pt N :=
  OperadicNerve.exists_vertex_preimage_of_hom (fun _ _ f => Surface.Hom.injective f)
    (Disk2Op s b) (Surface.IsDiskUnion b) (fun v => vertex_mem_fullSubcomplex_iff v) M m hm hN g

include hm in
/-- If the diagram, on the disks over `M`, of the restriction to disks of the map of an
invariant `P` is constant, then its value is the truth value of `P N` for every disjoint union
`N` of model disks with a morphism to `M`. -/
theorem eq_of_fromPreimage_comp_ofInvariant_eq_const (c : (nerve PropFam.{u + 1}) _⦋0⦌)
    (h : (Disk2Op s b).fromPreimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
      (underlying (Mfld2Op.{u} s).2).ι) ≫ (Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP =
        const c)
    {N : Surface.{u} s} (hN : N.IsDiskUnion b) (g : N ⟶ M) :
    c = nerveEquiv.symm (PropFam.of fun _ : Fin 1 => P N) := by
  obtain ⟨k, hk⟩ := exists_vertex_disksOver_of_hom b M m hm hN g
  have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) k) h
  have h2 : (Mfld2Op.ofInvariant P hP).app _
      (((Disk2Op s b).fromPreimage _ ≫ (Disk2Op s b).ι).app _ k) = c :=
    h1.trans (const_app_vertex c k)
  rw [hk, Mfld2Op.ofInvariant_app_pt] at h2
  exact h2.symm

include hm in
/-- Left Kan extensions from disks at a surface, with values in truth values: the cocone that
the map of an invariant `P` makes on the disks over `M` is a colimit cocone exactly when `M`
has the property `P` only if some disjoint union of model disks with the property `P` has a
morphism to `M`. -/
theorem exists_isColimitCocone_coconeOver_iff :
    (∃ (h : ((Disk2Op s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (Mfld2Op.{u} s).2).ι) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{u + 1}).ι =
        ((((Disk2Op s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (Mfld2Op.{u} s).2).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            (underlying (Mfld2Op.{u} s).2).ι ≫ Mfld2Op.ofInvariant P hP ∧
        x.1 = (Mfld2Op.ofInvariant P hP).app _ m.1 ∧ IsColimitCocone h x) ↔
      (P M → ∃ N : Surface.{u} s, N.IsDiskUnion b ∧ Nonempty (N ⟶ M) ∧ P N) :=
  OperadicNerve.exists_isColimitCocone_cocone_ofInvariant_iff P hP
    (fun _ _ f => Surface.Hom.injective f) (Disk2Op s b) (Surface.IsDiskUnion b)
    (fun v => vertex_mem_fullSubcomplex_iff v) M m hm

include hm in
/-- Left Kan extensions along the inclusion of disks, with values in truth values: the cocone
that the functor of an invariant `P` makes on the disks over `M` is a colimit cocone exactly
when `M` has the property `P` only if some disjoint union of model disks with the property `P`
has a morphism to `M`. -/
theorem isColimitCocone_cocone_underlyingOfInvariant_iff :
    IsColimitCocone
        (((((Disk2Op s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (Mfld2Op.{u} s).2).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            Mfld2Op.underlyingOfInvariant P hP)
        ((Mfld2Op.underlyingOfInvariant P hP).app _ m) ↔
      (P M → ∃ N : Surface.{u} s, N.IsDiskUnion b ∧ Nonempty (N ⟶ M) ∧ P N) := by
  rw [← exists_isColimitCocone_coconeOver_iff P hP b M m hm]
  constructor
  · intro hcol
    refine ⟨_, _, ?_, rfl, hcol⟩
    unfold Mfld2Op.underlyingOfInvariant
    rw [Category.assoc, underlyingMap_ι]
  · rintro ⟨h', x, he, hx, hcol⟩
    have h1 : h' = ((((Disk2Op s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (Mfld2Op.{u} s).2).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
          Mfld2Op.underlyingOfInvariant P hP := by
      rw [← cancel_mono (underlying PropFam.proj.{u + 1}).ι, he]
      unfold Mfld2Op.underlyingOfInvariant
      simp only [Category.assoc, underlyingMap_ι]
    have h2 : x = (Mfld2Op.underlyingOfInvariant P hP).app _ m := Subtype.ext hx
    rw [← h1, ← h2]
    exact hcol

/-- The cocone that the map of an invariant makes on the disks over a surface is a cocone in
the underlying ∞-category of truth values, with the value of the map at the surface as its
vertex. -/
theorem exists_cocone_coconeOver :
    ∃ (h : ((Disk2Op s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (Mfld2Op.{u} s).2).ι) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{u + 1}).ι =
        ((((Disk2Op s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (Mfld2Op.{u} s).2).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            (underlying (Mfld2Op.{u} s).2).ι ≫ Mfld2Op.ofInvariant P hP ∧
        x.1 = (Mfld2Op.ofInvariant P hP).app _ m.1 ∧ ι₁ ≫ h = const x :=
  OperadicNerve.exists_cocone_cocone_ofInvariant P hP (Disk2Op s b) m

end Invariant

end FactorizationHomology
