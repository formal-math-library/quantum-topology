import Canon.DerivedGeometry.Etale
import Canon.InfinityCat.AugmentedCechNerve
import Canon.InfinityCat.PowerFunctor
import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.DiscreteCoconeLifting
import Canon.Lemmas.InfinityCat.MonoLocal
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Animated algebras with zero components, as a left fibration

The animated algebras whose components form the zero ring span a left fibration over animated
algebras with one point over each of them and no point over the others.  An algebra with a
faithfully flat map to a zero algebra is zero.

## Main results

* `InfinityCat.IsColimitCocone.nonempty_edge_of_discrete`: the vertex of a colimit cocone on a
  discrete diagram maps to every vertex receiving edges from all vertices of the diagram.
* `InfinityCat.IsAugmentedCechConerve.forall_vertex`: properties along an augmented conerve.
* `DerivedGeometry.zeroLocus`: the left fibration.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace InfinityCat

/-- If every vertex of a discrete diagram has an edge to a vertex `z`, so does the vertex of a
colimit cocone on the diagram. -/
theorem IsColimitCocone.nonempty_edge_of_discrete {T : Type u} {X : SSet.{u}}
    {h : nerve (Discrete T) ⊗ Δ[1] ⟶ X} {a z : X _⦋0⦌} (hh : IsColimitCocone h a)
    (e : ∀ i, Edge ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm (Discrete.mk i))) z) :
    Nonempty (Edge a z) := by
  let c : nerve (Discrete T) ⊗ Δ[1] ⟶ X :=
    { app := fun d => ↾fun x =>
        (SSet.yonedaEquiv.symm (e (DiscreteShape.index x.1)).edge).app d x.2
      naturality := fun d d' θ => by
        ext ⟨x, t⟩
        change (SSet.yonedaEquiv.symm
          (e (DiscreteShape.index ((nerve (Discrete T)).map θ x))).edge).app d'
            ((Δ[1] : SSet.{u}).map θ t) = _
        rw [DiscreteShape.index_map]
        exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm (e (DiscreteShape.index x)).edge) θ t }
  have hext : ∀ f g : nerve (Discrete T) ⟶ X,
      (∀ i, f.app (op ⦋0⦌) (nerveEquiv.symm (Discrete.mk i)) =
        g.app (op ⦋0⦌) (nerveEquiv.symm (Discrete.mk i))) → f = g := fun f g hfg => by
    ext d s
    rw [DiscreteShape.eq_const_index s]
    exact (NatTrans.naturality_apply f _ _).trans
      ((congrArg _ (hfg _)).trans (NatTrans.naturality_apply g _ _).symm)
  have h₀ : ι₀ ≫ c = ι₀ ≫ h := hext _ _ fun i => by
    refine Eq.trans ?_ (e i).src_eq
    exact congrArg _ (stdSimplex.obj₀Equiv.injective rfl) |>.trans
      (InfinityCat.yonedaEquiv_symm_app_zero _)
  have h₁ : ι₁ ≫ c = SSet.const z := hext _ _ fun i => by
    refine Eq.trans ?_ (SSet.const_app_vertex _ _).symm
    refine Eq.trans ?_ (e i).tgt_eq
    exact congrArg _ (stdSimplex.obj₀Equiv.injective rfl) |>.trans
      (InfinityCat.yonedaEquiv_symm_app_one _)
  obtain ⟨ha, ⟨f⟩⟩ := hh.exists_edge_coconeVertexOf h₀ h₁
  exact ⟨(f.map (altSlice.forget (ι₀ ≫ h))).ofEq (yonedaEquiv_const a) (yonedaEquiv_const z)⟩

/-- A map to a nerve reads the ends of an edge as the objects of its image. -/
theorem obj_app_edge {C : Type*} [Category C] {X : SSet} (φ : X ⟶ nerve C) {x y : X _⦋0⦌}
    (f : Edge x y) :
    (φ.app (op ⦋1⦌) f.edge).obj (0 : Fin 2) = (φ.app (op ⦋0⦌) x).obj (0 : Fin 1) ∧
      (φ.app (op ⦋1⦌) f.edge).obj (1 : Fin 2) = (φ.app (op ⦋0⦌) y).obj (0 : Fin 1) :=
  ⟨congrArg (fun c : ComposableArrows C 0 => c.obj 0) (f.map φ).src_eq,
    congrArg (fun c : ComposableArrows C 0 => c.obj 0) (f.map φ).tgt_eq⟩

/-- A property of vertices that passes along edges, and back along `f`, holds on all of an
augmented Čech conerve of `f` once it holds on the conerve. -/
theorem IsAugmentedCechConerve.forall_vertex {D : SSet.{u}} {a b : D _⦋0⦌} {f : Edge a b}
    {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ D} (hX : IsAugmentedCechConerve f X)
    {P : D _⦋0⦌ → Prop} (hP : ∀ {x y}, Edge x y → P x → P y) (hf : P b → P a)
    (hcos : ∀ n : SimplexCategory, P (X.app (op ⦋0⦌) (nerveEquiv.symm
      (AsSmall.up.obj (WithInitial.of n : AugmentedSimplexCategory)))))
    (v : (nerve (AsSmall.{u} AugmentedSimplexCategory) : SSet.{u}) _⦋0⦌) :
    P (X.app (op ⦋0⦌) v) := by
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective v
  obtain n | _ := n
  · exact hcos n
  obtain ⟨F, ⟨⟨g, hg⟩, -⟩, H, h₀, h₁, hH⟩ := hX
  let d : D.op _⦋0⦌ := opObjEquiv.symm a
  let s := altSliceOver.forget (SSet.yonedaEquiv.symm d)
  let idx : AugmentedSimplexCategory →
      (nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) : SSet.{u}) _⦋0⦌ :=
    fun x => nerveEquiv.symm (AsSmall.up.obj (op x))
  let val : AugmentedSimplexCategory → D _⦋0⦌ := fun x =>
    opObjEquiv (s.app _ ((augmentedSimplicialPower F).app _ (idx x)))
  have hedge : ∀ x : AugmentedSimplexCategory,
      Nonempty (Edge (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x))) (val x)) ∧
      Nonempty (Edge (val x) (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x)))) := fun x => by
    let e := homotopyEdge H (idx x)
    have he : IsInvertibleEdge e :=
      isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (component_eq_app_σ H (idx x)) (hH _)
    obtain ⟨l, -⟩ := he
    have e₀ : (ι₀ ≫ H).app _ (idx x) = opObjEquiv.symm (val x) := by
      rw [h₀]
      rfl
    have e₁ : (ι₁ ≫ H).app _ (idx x) =
        opObjEquiv.symm (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x))) := by
      rw [h₁]
      exact congrArg (fun t => opObjEquiv.symm (X.app (op ⦋0⦌) t)) (ComposableArrows.ext₀ rfl)
    obtain ⟨p, -⟩ := exists_opEdge_eq (e.ofEq e₀ e₁)
    obtain ⟨q, -⟩ := exists_opEdge_eq (l.ofEq e₁ e₀)
    exact ⟨⟨p⟩, ⟨q⟩⟩
  obtain ⟨⟨a₁⟩, -⟩ := hedge (WithInitial.of ⦋0⦌)
  obtain ⟨l, -⟩ := hg
  obtain ⟨p, -⟩ := exists_opEdge_eq (l.map s)
  have hb : P b := by
    refine hP (p.ofEq ?_ ?_) (hP a₁ (hcos ⦋0⦌))
    · exact congrArg (fun t => opObjEquiv (s.app (op ⦋0⦌) (F.app _ t))) (ComposableArrows.ext₀ rfl)
    · exact congrArg opObjEquiv
        ((altSliceOver.forget_app_coneVertex _ _ _).trans (opEdge f).src_eq)
  obtain ⟨-, ⟨a₂⟩⟩ := hedge WithInitial.star
  let w := (augmentedSimplicialPower F).app _ (idx WithInitial.star)
  have hw : (ι₁ ≫ altSliceOver.cocone d).app (op ⦋0⦌) w = d := by
    rw [altSliceOver.ι₁_cocone]
    exact const_app_vertex _ _
  obtain ⟨q, -⟩ := exists_opEdge_eq ((homotopyEdge (altSliceOver.cocone d) w).ofEq
    (congrArg (fun φ => φ.app (op ⦋0⦌) w) (altSliceOver.ι₀_cocone d)) hw)
  exact hP a₂ (hP q (hf hb))

end InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The animated algebras whose components form the zero ring, with their inclusion. -/
def zeroLocus : Over (animatedAlgebras k) :=
  Over.mk (InfinityCat.fullSubcomplex (animatedAlgebras k)
    {A | Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))}).ι

/-- The inclusion is a monomorphism. -/
instance mono_zeroLocus : Mono (zeroLocus k).hom := inferInstanceAs (Mono (Subfunctor.ι _))

/-- It is a left fibration, as the zero ring maps only to zero rings. -/
theorem leftFibrations_zeroLocus : leftFibrations (zeroLocus k).hom :=
  leftFibrations_fullSubcomplex_ι (X := animatedAlgebras k)
    {A | Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))}
    fun _ _ e h => subsingleton_piZero_of_edge e h

variable {k}

/-- The vertices under a map to the zero locus have zero components. -/
theorem subsingleton_piZero_of_hom {T : Over (animatedAlgebras k)} (φ : T ⟶ zeroLocus k)
    (v : T.left _⦋0⦌) :
    Subsingleton ((animatedAlgebras.piZeroChain (T.hom.app (op ⦋0⦌) v)).obj (0 : Fin 1)) := by
  rw [← Over.w φ]
  exact vertex_mem_fullSubcomplex_iff_pred _ _ |>.1 (φ.left.app (op ⦋0⦌) v).2

/-- A map over animated algebras lifts to the zero locus when its vertices have zero
components. -/
theorem nonempty_hom_zeroLocus {T : Over (animatedAlgebras k)}
    (h : ∀ v : T.left _⦋0⦌,
      Subsingleton ((animatedAlgebras.piZeroChain (T.hom.app (op ⦋0⦌) v)).obj (0 : Fin 1))) :
    Nonempty (T ⟶ zeroLocus k) :=
  ⟨Over.homMk (Subcomplex.lift T.hom (by
    rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact h _)) (Subcomplex.lift_ι _ _)⟩

/-- An algebra with a faithfully flat map to a zero algebra is zero. -/
theorem subsingleton_piZero_of_isFaithfullyFlat {A B : (animatedAlgebras k) _⦋0⦌}
    (f : Edge A B) (hf : animatedAlgebras.IsFaithfullyFlat f.edge)
    (hB : Subsingleton ((animatedAlgebras.piZeroChain B).obj (0 : Fin 1))) :
    Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)) := by
  obtain ⟨e₀, e₁⟩ := InfinityCat.obj_app_edge (animatedAlgebras.piZero k) f
  have h₁ : Subsingleton ((animatedAlgebras.piZeroChain f.edge).obj (1 : Fin 2)) :=
    (congrArg (fun R : CommAlgCat.{u} k => Subsingleton R) e₁).mpr hB
  exact (congrArg (fun R : CommAlgCat.{u} k => Subsingleton R) e₀).mp
    (RingHom.FaithfullyFlat.injective hf.2).subsingleton

end DerivedGeometry

end
