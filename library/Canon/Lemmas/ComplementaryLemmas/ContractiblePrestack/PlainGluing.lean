import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Constant
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.FurtherTheory.IntegralKernel.ClassifyingPrestack

/-!
# Gluing plain categories does not see loops

Let `D` be a functor from prestacks to categories, such as the homotopy categories of D-modules.
For a prestack `Y` and objects `V`, `W` of `D(pt)` consider the families of maps between the
pullbacks of `V` and `W` to the affine schemes over `Y` that are compatible with pullback: these are
the maps in the limit of the categories `D(S)` over the affine schemes `S ⟶ Y`.  If `Y` is the
constant prestack of a connected space, then every such family comes from exactly one map `V ⟶ W`.
For D-modules on a circle this is wrong before one passes to homotopy categories:
`ComplementaryLemmas.ContractiblePrestack.not_isFullyFaithful_circle`.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.existsUnique_of_plainFamily`
* `ComplementaryLemmas.ContractiblePrestack.existsUnique_of_plainFamily_classifyingPrestack`
-/

universe v w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack FurtherTheory.IntegralKernel

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

section HEq

variable {C D : Type*} [Category* C] [Category* D] {X X' Y Y' : C}

/-- A map, with other names for its source and target. -/
theorem exists_hom_heq (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) : ∃ f' : X' ⟶ Y', HEq f f' := by
  subst hX hY
  exact ⟨f, HEq.rfl⟩

/-- Functors respect equality of maps between equal objects. -/
theorem map_heq (F : C ⥤ D) (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : HEq f f') : HEq (F.map f) (F.map f') := by
  subst hX hY
  rw [eq_of_heq h]

end HEq

variable {k : Type u} [CommRing k]

variable (k) in
/-- The point is a retract of the spectrum of the ground ring. -/
theorem exists_section_spec_ground : ∃ (A : (animatedAlgebras k) _⦋0⦌)
    (s : point k ⟶ Prestack.Spec A), s ≫ toPoint (Prestack.Spec A) = 𝟙 _ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations (HomInitial.trivialFibrations_forget
    (isStronglyInitial_ofAlgebraFunctor_ground k).isHomInitial)
  exact ⟨_, ObjectProperty.homMk (Over.homMk s hs),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hs)⟩

/-- **On the constant prestack of a connected space every family of maps over the affine schemes
comes from exactly one map on the point.**  The family is compatible with pullback: two maps from an
affine scheme to the prestack count as equal if a path joins them. -/
theorem existsUnique_of_plainFamily {K : SSet.{u + 1}} [KanComplex K]
    (hK : ∀ a b : K _⦋0⦌, Nonempty (Edge a b)) (a : K _⦋0⦌) (D : (Prestack k)ᵒᵖ ⥤ Cat.{v, w})
    {V W : D.obj (op (point k))}
    (φ : ∀ (A : (animatedAlgebras k) _⦋0⦌) (_ : Prestack.Spec A ⟶ constantPrestack k K),
      (D.map (toPoint (Prestack.Spec A)).op).toFunctor.obj V ⟶
        (D.map (toPoint (Prestack.Spec A)).op).toFunctor.obj W)
    (hφ : ∀ (A B : (animatedAlgebras k) _⦋0⦌) (g : Prestack.Spec A ⟶ constantPrestack k K)
      (g' : Prestack.Spec B ⟶ constantPrestack k K) (h : Prestack.Spec B ⟶ Prestack.Spec A),
      (∃ e : Edge ((Hom.points (h ≫ g)).app _ (Spec.identityPoint B))
        ((Hom.points g').app _ (Spec.identityPoint B)),
          (constantPrestack k K).proj.app _ e.edge = (animatedAlgebras k).σ 0 B) →
        HEq ((D.map h.op).toFunctor.map (φ A g)) (φ B g')) :
    ∃! f : V ⟶ W, ∀ A g, φ A g = (D.map (toPoint (Prestack.Spec A)).op).toFunctor.map f := by
  obtain ⟨A₀, s, hs⟩ := exists_section_spec_ground k
  let t (A : (animatedAlgebras k) _⦋0⦌) := toPoint (Prestack.Spec A)
  let b : point k ⟶ constantPrestack k K :=
    ObjectProperty.homMk (Over.homMk (lift (𝟙 _) (SSet.const a)) (lift_fst _ _))
  have hst : D.map (t A₀).op ≫ D.map s.op = 𝟙 _ := by
    rw [← D.map_comp, ← op_comp, hs, op_id, D.map_id]
  have h₀ (X : D.obj (op (point k))) :
      (D.map s.op).toFunctor.obj ((D.map (t A₀).op).toFunctor.obj X) = X :=
    congrArg (fun F : D.obj (op (point k)) ⟶ D.obj (op (point k)) => F.toFunctor.obj X) hst
  obtain ⟨f, hf⟩ := exists_hom_heq (h₀ V) (h₀ W) ((D.map s.op).toFunctor.map (φ A₀ (t A₀ ≫ b)))
  refine ⟨f, fun A g => ?_, fun f' hf' => ?_⟩
  · have h₂ : D.map (t A ≫ s).op = D.map s.op ≫ D.map (t A).op := by
      rw [← D.map_comp, op_comp]
    refine eq_of_heq ((hφ A₀ A (t A₀ ≫ b) g (t A ≫ s) ?_).symm.trans
      ((congr_arg_heq (fun F : D.obj _ ⟶ D.obj _ => F.toFunctor.map (φ A₀ (t A₀ ≫ b))) h₂).trans
        (map_heq (D.map (t A).op).toFunctor (h₀ V) (h₀ W) hf)))
    have hx (f : Prestack.Spec A ⟶ constantPrestack k K) :
        (((Hom.points f).app _ (Spec.identityPoint A)).1 : (animatedAlgebras k) _⦋0⦌) = A :=
      (congrArg (fun F : (Prestack.Spec A).points ⟶ _ => F.app _ (Spec.identityPoint A))
        (Hom.points_proj f)).trans (Spec.proj_identityPoint A)
    obtain ⟨γ⟩ := hK ((Hom.points ((t A ≫ s) ≫ t A₀ ≫ b)).app _ (Spec.identityPoint A)).2
      ((Hom.points g).app _ (Spec.identityPoint A)).2
    exact ⟨Edge.mk ((animatedAlgebras k).σ 0 A, γ.edge)
      (Prod.ext ((Edge.id A).src_eq.trans (hx _).symm) γ.src_eq)
      (Prod.ext ((Edge.id A).tgt_eq.trans (hx _).symm) γ.tgt_eq), rfl⟩
  · exact eq_of_heq ((congr_arg_heq (fun F : D.obj (op (point k)) ⟶ D.obj (op (point k)) =>
      F.toFunctor.map f') hst).symm.trans ((heq_of_eq (congrArg (D.map s.op).toFunctor.map
        (hf' A₀ (t A₀ ≫ b)).symm)).trans hf))

/-- **On the classifying prestack of a discrete group every family of maps over the affine schemes
comes from exactly one map on the point.** -/
theorem existsUnique_of_plainFamily_classifyingPrestack (G : Type (u + 1)) [Group G]
    (D : (Prestack k)ᵒᵖ ⥤ Cat.{v, w}) {V W : D.obj (op (point k))}
    (φ : ∀ (A : (animatedAlgebras k) _⦋0⦌) (_ : Prestack.Spec A ⟶ classifyingPrestack k G),
      (D.map (toPoint (Prestack.Spec A)).op).toFunctor.obj V ⟶
        (D.map (toPoint (Prestack.Spec A)).op).toFunctor.obj W)
    (hφ : ∀ (A B : (animatedAlgebras k) _⦋0⦌) (g : Prestack.Spec A ⟶ classifyingPrestack k G)
      (g' : Prestack.Spec B ⟶ classifyingPrestack k G) (h : Prestack.Spec B ⟶ Prestack.Spec A),
      (∃ e : Edge ((Hom.points (h ≫ g)).app _ (Spec.identityPoint B))
        ((Hom.points g').app _ (Spec.identityPoint B)),
          (classifyingPrestack k G).proj.app _ e.edge = (animatedAlgebras k).σ 0 B) →
        HEq ((D.map h.op).toFunctor.map (φ A g)) (φ B g')) :
    ∃! f : V ⟶ W, ∀ A g, φ A g = (D.map (toPoint (Prestack.Spec A)).op).toFunctor.map f :=
  have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj G)
  existsUnique_of_plainFamily (K := nerve (SingleObj G)) (fun a b => by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
    obtain rfl : x = y := Subsingleton.elim (α := Unit) x y
    exact ⟨Edge.id _⟩) (nerveEquiv.symm (SingleObj.star G)) D φ hφ

end ComplementaryLemmas.ContractiblePrestack

end
