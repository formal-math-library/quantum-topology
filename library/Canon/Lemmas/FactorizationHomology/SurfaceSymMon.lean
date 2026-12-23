/-
Symmetric monoidal functors on the infinity-category of surfaces given by invariants.
-/
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.FactorizationHomology.SurfaceHomologyFunctor
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Symmetric monoidal functors on surfaces given by invariants

* `InfinityCat.areNaturallyEquivalentOver_self`: the constant transformation.
* `FactorizationHomology.Mfld2Op.exists_hom_disjointUnion_of_isCoCartesianEdge`: a member of
  the target of a coCartesian edge of surfaces maps to a disjoint union of the members of the
  source that are sent to it.
* `FactorizationHomology.Mfld2Op.isSymMonFunctor_ofInvariant`: an invariant that every
  disjoint union gets from one of its members is a symmetric monoidal functor to truth values,
  as are the invariants `false` and `has a boundary point`; `true` is not.
* `FactorizationHomology.Mfld2Op.isLeftKanExtendedFromDisk2_ofInvariant_of_forall`: a criterion
  for a left Kan extension with values in truth values, and two applications of it.
* `FactorizationHomology.Mfld2Op.not_areNaturallyEquivalentOver_ofInvariant`: the restrictions
  to disks of two invariants that differ at the plane are not equivalent.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace InfinityCat

variable {C D S : SSet.{u}}

/-- The constant transformation makes every map equivalent to itself over an inner
fibration. -/
theorem areNaturallyEquivalentOver_self (q : D ⟶ S) [InnerFibration q] (F : C ⟶ D) :
    AreNaturallyEquivalentOver q F F :=
  areNaturallyEquivalentOver_of_transformation (fst C Δ[1] ≫ F) (by rw [ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc]) (Category.assoc _ _ _) fun k =>
    isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ k)) (component_fst_comp F k).symm
      (isInvertibleEdge_id _)

end InfinityCat

namespace FactorizationHomology

variable {s : Bool}

namespace Mfld2Op

/-- Let the edge of a morphism of families `F : X ⟶ Y` be coCartesian in the ∞-category of
surfaces.  A member `Y j` maps to a surface covered by the images of the members of `X` that
`F` sends to it. -/
theorem exists_hom_disjointUnion_of_isCoCartesianEdge
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)} (F : X ⟶ Y)
    (he : IsCoCartesianEdge (Mfld2Op.{u} s).2 (OperadicNerve.edge F)) (j : Fin Y.1) :
    ∃ (S : Surface.{u} s)
      (inc : ∀ i : {i : Fin X.1 // OperadicNerve.Fam.Hom.index F i = some j}, X.2 i ⟶ S),
      Nonempty (Y.2 j ⟶ S) ∧ ⋃ i, Set.range (Surface.Hom.toContinuousMap (inc i)) = Set.univ := by
  choose Z inc _ hZ using fun j : Fin Y.1 =>
    exists_isDisjointUnion (U := Surface.forget.{u} s) (Surface.continuous_comp.{u} s)
      (fun _ => True)
      ⟨(Surface.plane.{u} s).restrict ⊥, trivial, Surface.isEmpty_restrict_bot _,
        fun W => Surface.nonempty_unique_hom_of_isEmpty _ W⟩
      (fun A B _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
        ⟨S, inl, inr, trivial, h⟩)
      {i : Fin X.1 // OperadicNerve.Fam.Hom.index F i = some j} (fun i => X.2 i)
      fun _ => trivial
  let A := OperadicNerve.memberSubcomplex (Surface.forget.{u} s)
    (Surface.continuous_comp.{u} s) fun _ => True
  have hA : ∀ {P Q : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
      (G : P ⟶ Q), OperadicNerve.edge G ∈ A.obj (op ⦋1⦌) := fun G v i => trivial
  obtain ⟨H, hH⟩ := OperadicNerve.exists_hom_of_isCoCartesianEdge A F
    (OperadicNerve.Fam.pushHom X (OperadicNerve.Fam.Hom.index F) Z inc hZ) some (hA _) (hA _)
    (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ he) fun i => by
      rw [OperadicNerve.Fam.index_pushHom]
      cases OperadicNerve.Fam.Hom.index F i <;> rfl
  obtain ⟨f, -⟩ := OperadicNerve.Fam.Hom.exists_of_index_eq_some H (a := j) (b := j)
    (by rw [hH])
  exact ⟨Z j, inc j, ⟨f⟩, (hZ j).2.2.1⟩

variable (P : Surface.{u} s → Prop) (hP : ∀ ⦃M N : Surface.{u} s⦄, (M ⟶ N) → P M → P N)

/-- An invariant is a symmetric monoidal functor to truth values when it holds at a surface
covered by disjoint images of surfaces only if it holds at one of them. -/
theorem isSymMonFunctor_ofInvariant
    (h : ∀ {ι : Type} (M : ι → Surface.{u} s) (S : Surface.{u} s) (inc : ∀ i, M i ⟶ S),
      ⋃ i, Set.range (Surface.Hom.toContinuousMap (inc i)) = Set.univ → P S → ∃ i, P (M i)) :
    IsSymMonFunctor (Mfld2Op.{u} s).2 PropFam.proj.{u + 1} (Mfld2Op.ofInvariant P hP) := by
  refine ⟨Mfld2Op.ofInvariant_comp_proj P hP, fun e he => ?_⟩
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  rw [Mfld2Op.ofInvariant_app_edge]
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  obtain ⟨S, inc, ⟨f⟩, hS⟩ := exists_hom_disjointUnion_of_isCoCartesianEdge F he j
  obtain ⟨i, hi⟩ := h _ S inc hS (hP f hj)
  exact ⟨i.1, i.2, hi⟩

/-- The invariant that no surface has is a symmetric monoidal functor. -/
theorem isSymMonFunctor_ofInvariant_false (s : Bool) :
    IsSymMonFunctor (Mfld2Op.{u} s).2 PropFam.proj.{u + 1}
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  isSymMonFunctor_ofInvariant _ _ fun _ _ _ _ h => h.elim

/-- Having a boundary point is a symmetric monoidal functor to truth values. -/
theorem isSymMonFunctor_ofInvariant_boundary (s : Bool) :
    IsSymMonFunctor (Mfld2Op.{u} s).2 PropFam.proj.{u + 1}
      (Mfld2Op.ofInvariant (fun M : Surface.{u} s => ∃ x : M, M.corners.IsBoundaryPoint x)
        fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) :=
  isSymMonFunctor_ofInvariant _ _ fun M S inc hS ⟨x, hx⟩ => by
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hS ▸ Set.mem_univ x)
    exact ⟨i, y, (Surface.Hom.isBoundaryPoint_iff (inc i) y).1 hx⟩

/-- The invariant that every surface has is not a symmetric monoidal functor: it sends the
empty surface, the unit, to `true`. -/
theorem not_isSymMonFunctor_ofInvariant_true (s : Bool) :
    ¬ IsSymMonFunctor (Mfld2Op.{u} s).2 PropFam.proj.{u + 1}
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => True) fun _ _ _ h => h) := fun h => by
  have h1 := h.2 _ (OperadicNerve.isCoCartesianEdge_edge_of_isEmpty
    (Surface.isEmpty_restrict_bot (Surface.plane.{u} s))
    (fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z)
    (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj (Surface.forget.{u} s)
      (Surface.continuous_comp.{u} s) ((Surface.plane.{u} s).restrict ⊥))))
  rw [Mfld2Op.ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h1
  obtain ⟨a, -⟩ := (h1 (0 : Fin 1)).1 trivial
  exact a.elim0

/-- Two invariants of which the second holds at the plane and the first does not have
restrictions to disks that are not equivalent: an invertible edge of truth values does not
join `false` to `true`. -/
theorem not_areNaturallyEquivalentOver_ofInvariant (b : Bool) (Q : Surface.{u} s → Prop)
    (hQ : ∀ ⦃M N : Surface.{u} s⦄, (M ⟶ N) → Q M → Q N)
    (hPp : ¬ P (Surface.plane s)) (hQp : Q (Surface.plane s)) :
    ¬ AreNaturallyEquivalentOver PropFam.proj.{u + 1}
      ((Disk2Op.{u} s b).ι ≫ Mfld2Op.ofInvariant P hP)
      ((Disk2Op.{u} s b).ι ≫ Mfld2Op.ofInvariant Q hQ) := by
  intro H
  obtain ⟨h, h₀, h₁, hq, hinv⟩ := H.exists_invertibleTransformation
  have hmem : Mfld2Op.pt (Surface.plane.{u} s) ∈ (Disk2Op.{u} s b).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 fun i => by
      have : ∀ S : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s),
          S = ⟨1, fun _ => Surface.plane s⟩ → ∀ i, Surface.IsDiskUnion b (S.2 i) := by
        rintro _ rfl _
        exact Surface.IsDiskUnion.of_mem_models (by cases b <;> decide)
      exact this _ (OperadicNerve.family_vertex _) i
  let D : (Disk2Op.{u} s b : SSet.{u + 1}) _⦋0⦌ := ⟨_, hmem⟩
  have key : ∀ {x y : (nerve PropFam.{u + 1}) _⦋0⦌} (e : Edge x y) (p q : Prop),
      x = nerveEquiv.symm (PropFam.of fun _ : Fin 1 => p) →
      y = nerveEquiv.symm (PropFam.of fun _ : Fin 1 => q) → IsInvertibleEdge e → q → p := by
    rintro x y e p q rfl rfl he hq'
    have := (isInvertibleEdge_iff_isIso_homEquiv e).1 he
    let g := inv (nerve.homEquiv e)
    have h2 := congrFun (congrArg Subtype.val (IsIso.inv_hom_id (nerve.homEquiv e))) (0 : Fin 1)
    obtain ⟨a, ha, -⟩ := Option.bind_eq_some_iff.1 h2
    exact g.2 (0 : Fin 1) a ha hq'
  refine hPp (key (Edge.mk' (yonedaEquiv (lift (const D) (𝟙 Δ[1]) ≫ h))) _ _ ?_ ?_ (hinv D) hQp)
  · exact ((δ_one_component h D).trans (congrArg (fun f => f.app _ D) h₀)).trans
      (Mfld2Op.ofInvariant_app_pt P hP (Surface.plane s))
  · exact ((δ_zero_component h D).trans (congrArg (fun f => f.app _ D) h₁)).trans
      (Mfld2Op.ofInvariant_app_pt Q hQ (Surface.plane s))

/-- The functor of an invariant `P` is a left Kan extension from disks when every surface with
the property receives a disjoint union of model disks with it. -/
theorem isLeftKanExtendedFromDisk2_ofInvariant_of_forall (b : Bool)
    (h : ∀ M : Surface.{u} s, P M →
      ∃ N : Surface.{u} s, N.IsDiskUnion b ∧ Nonempty (N ⟶ M) ∧ P N) :
    IsLeftKanExtendedFromDisk2.{u, v} s b PropFam.proj (Mfld2Op.ofInvariant P hP) :=
  fun M _ => (exists_isColimitCocone_coconeOver_iff P hP b M (Mfld2Op.vertex M) rfl).2 (h M)

/-- The invariant that no surface has is a left Kan extension from disks. -/
theorem isLeftKanExtendedFromDisk2_ofInvariant_false (s b : Bool) :
    IsLeftKanExtendedFromDisk2.{u, v} s b PropFam.proj
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  isLeftKanExtendedFromDisk2_ofInvariant_of_forall _ _ b fun _ h => h.elim

/-- The invariant that every surface has is a left Kan extension from disks. -/
theorem isLeftKanExtendedFromDisk2_ofInvariant_true (s b : Bool) :
    IsLeftKanExtendedFromDisk2.{u, v} s b PropFam.proj
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => True) fun _ _ _ h => h) :=
  isLeftKanExtendedFromDisk2_ofInvariant_of_forall _ _ b fun M _ =>
    ⟨M.restrict ⊥, Surface.IsDiskUnion.of_isEmpty b _, ⟨M.ofRestrict ⊥⟩, trivial⟩

/-- Having a boundary point is not a left Kan extension from the disks without boundary. -/
theorem not_isLeftKanExtendedFromDisk2_ofInvariant_boundary (s : Bool) :
    ¬ IsLeftKanExtendedFromDisk2.{u, v} s false PropFam.proj
      (Mfld2Op.ofInvariant (fun M : Surface.{u} s => ∃ x : M, M.corners.IsBoundaryPoint x)
        fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) := fun h => by
  obtain ⟨N, hN, -, x, hx⟩ := (exists_isColimitCocone_coconeOver_iff _ _ false
      (Surface.disk s {1}) (Mfld2Op.vertex _) rfl).1 (h (Surface.disk s {1}) inferInstance)
    ⟨_, ModelDisk.isBoundaryPoint_orthant_zero (Finset.mem_singleton_self 1)⟩
  exact hN.not_isBoundaryPoint x hx

end Mfld2Op

end FactorizationHomology
