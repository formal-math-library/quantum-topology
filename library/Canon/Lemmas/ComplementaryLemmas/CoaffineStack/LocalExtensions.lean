import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.ExtensionSquares
import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.LocalLimits
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.AlgebraLimits
import Canon.Lemmas.DerivedGeometry.DGModule.ConcentratedModules
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.StrictPushoutSquare
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.Limits.LimitTransformation
import Canon.Lemmas.InfinityCat.Stable.JointlyConservative
import Canon.Lemmas.InfinityCat.Stable.StablePullbacks

/-!
# Trivial square-zero extensions are local for maps to connective algebras

Let `e : A ⟶ B` be a map of commutative dg algebras for which the connective algebras are local.
Then `k ⊕ T` is local for `e` whenever the homology of `T` is bounded below: it is built by fibre
products from connective algebras.

## Main results

* `ComplementaryLemmas.CoaffineStack.isFinalCone_of_forget`: limit cones of algebras are detected on the
  underlying objects.
* `ComplementaryLemmas.CoaffineStack.isLocalObject_toAlgebras`: extensions by complexes with homology
  bounded below are local.
-/

universe v u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SSet InfinityCat
open CoherentNerve (strictSquare)
open DerivedGeometry DerivedGeometry.SemifreeModule
open FoundationalLemmas.SigmaInfinity FurtherNotions.PerfectModules

attribute [local instance 2000] Preorder.smallCategory

namespace ComplementaryLemmas.CoaffineStack

/-- **Limit cones of commutative algebras are detected on the underlying objects**, if these have
limits of the shape in question. -/
theorem isFinalCone_of_forget {L V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q)
    (hlim : ∀ d : L ⟶ (underlying q : SSet.{u}), ∃ (h : L ⊗ Δ[1] ⟶ (underlying q : SSet.{u}))
      (y : (underlying q : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const y ∧ IsFinalCone h y)
    {c : L ⊗ Δ[1] ⟶ commutativeAlgebras q} {b : (commutativeAlgebras q) _⦋0⦌}
    (hb : ι₀ ≫ c = const b)
    (hc : IsFinalCone (c ≫ commutativeAlgebraForget q) ((commutativeAlgebraForget q).app _ b)) :
    IsFinalCone c b := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras q) := quasicategory_commutativeAlgebras
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨h, x, h₁, h₀, hh, hv⟩ :=
    CochainAlgebras.exists_isFinalCone_commutativeAlgebras hq hlim (ι₁ ≫ c)
  exact (IsFinalCone.iff_forall_comp (ι := Unit) (G := fun _ => commutativeAlgebraForget q)
    (fun e he => isConservative_commutativeAlgebraForget e (he ())) h₀ hh (fun _ => hv) h₁.symm
    hb).2 fun _ => hc

/-- A commutative square of a category, as a square of the nerve. -/
def nerveSquare {D : Type u} [Category.{v} D] (S : Fin 2 × Fin 2 ⥤ D) :
    (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ nerve D where
  app _ := ↾fun x => (CoherentNerve.squareVertices x).monotone.functor ⋙ S
  naturality _ _ _ := rfl

/-- The corners of the square. -/
theorem nerveSquare_app_vertex {D : Type u} [Category.{v} D] (S : Fin 2 × Fin 2 ⥤ D)
    (a b : Fin 2) : (nerveSquare S).app _ (unitSquareVertex a b) =
      nerveEquiv.symm (S.obj (a, b)) :=
  ComposableArrows.ext₀ rfl

variable {k : Type u} [Field k] [Algebra ℚ k] {L K P : SemifreeModule (groundAlgebra k).obj}
  {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule}

/-- The complexes underlying the square of algebras. -/
theorem nerveSquare_toAlgebras_forget
    (S : Fin 2 × Fin 2 ⥤ SemifreeModuleCat (groundAlgebra k).obj) :
    (nerveSquare S ≫ toAlgebras k) ≫ commutativeAlgebraForget (vectProj k) =
      strictSquare (S ⋙ extensionFunctor k ⋙ moduleFunctor (groundSemifree k)) ≫
        (moduleNerveIso (groundSemifree k)).hom := by
  rw [Category.assoc, toAlgebras_forget, ← moduleFunctor_toModuleCategory]
  rfl

/-- **The fibre products of complexes give fibre products of algebras.** -/
theorem isFinalCone_nerveSquare_toAlgebras {h : L.basis → K.basis} {e : P.basis → K.basis}
    (hq : IsCellQuotient i q h e) :
    IsFinalCone (cospanCollapse ≫ nerveSquare (fibreSquare hq.incl_comp_proj) ≫ toAlgebras k)
      ((nerveSquare (fibreSquare hq.incl_comp_proj) ≫ toAlgebras k).app _
        (unitSquareVertex 0 0)) := by
  have hst := isStableCategory_moduleCategory (groundSemifree k)
  have := hst.quasicategory
  have : Quasicategory (SimplicialNerve (semifreeModules (groundSemifree k)).Obj) :=
    quasicategory_of_iso (moduleNerveIso (groundSemifree k)).symm
  refine isFinalCone_of_forget (isSymmetricMonoidal_modProj (groundSemifree k))
    (exists_isFinalCone_of_isStableCategory hst) (ι₀_cospanCollapse_comp _) ?_
  have key : ∀ {S X Y Z : SSet.{u + 1}} {c : (Λ[2, 2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ S} {v : S _⦋0⦌}
      {G : S ⟶ X} {F : X ⟶ Y} {G' : S ⟶ Z} {F' : Z ⟶ Y}, G ≫ F = G' ≫ F' →
      IsFinalCone ((c ≫ G') ≫ F') (F'.app _ (G'.app _ v)) →
        IsFinalCone ((c ≫ G) ≫ F) (F.app _ (G.app _ v)) := fun {S X Y Z c v G F G' F'} h h' => by
    have hv : F.app _ (G.app _ v) = F'.app _ (G'.app _ v) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v
    rwa [Category.assoc, h, hv, ← Category.assoc]
  exact key (nerveSquare_toAlgebras_forget (fibreSquare hq.incl_comp_proj))
    (CochainAlgebras.isFinalCone_comp_of_isEquivalence
      (isEquivalence_of_isIso (moduleNerveIso (groundSemifree k)).hom) (ι₀_cospanCollapse_comp _)
      ((isPullbackSquare_iff_isFinalCone _).1 (isPullbackSquare_extension hq)))

/-- Retracts of local objects are local. -/
theorem isLocalObject_of_retract {C : SSet.{u}} [Quasicategory C] {a b x z : C _⦋0⦌} {e : Edge a b}
    {i : Edge z x} {r : Edge x z} (h : Edge.CompStruct i r (Edge.id z))
    (hx : IsLocalObject {e.edge} x) : IsLocalObject {e.edge} z := by
  refine isLocalObject_iff_bijective.2 fun M => ?_
  have hM := isLocalObject_iff_bijective.1 hx M
  have hir : constCls M i ≫ constCls M r = 𝟙 _ := (constCls_comp h).trans (constCls_id M z)
  refine ⟨fun m m' hm => ?_, fun w => ?_⟩
  · have h' : m ≫ constCls M i = m' ≫ constCls M i := hM.1 (by
      simp only [← Category.assoc]
      exact congrArg (· ≫ constCls M i) hm)
    have := congrArg (· ≫ constCls M r) h'
    simpa only [Category.assoc, hir, Category.comp_id] using this
  · obtain ⟨y, hy⟩ := hM.2 (w ≫ constCls M i)
    refine ⟨y ≫ constCls M r, ?_⟩
    have := congrArg (· ≫ constCls M r) hy
    simpa only [Category.assoc, hir, Category.comp_id] using this

/-- A functor keeps locality of retracts. -/
theorem isLocalObject_app_of_retract {D : Type u} [Category.{v} D] {C : SSet.{max u v}}
    [Quasicategory C] (G : nerve D ⟶ C) {a b : C _⦋0⦌} {e : Edge a b} {X Y : D} (r : Retract X Y)
    (hY : IsLocalObject {e.edge} (G.app _ (nerveEquiv.symm Y))) :
    IsLocalObject {e.edge} (G.app _ (nerveEquiv.symm X)) := by
  obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff r.i r.r (𝟙 X)).2 r.retract
  have hX : (nerve.edgeMk (𝟙 X)).map G = Edge.id (G.app (op ⦋0⦌) (nerveEquiv.symm X)) :=
    (congrArg (Edge.map · G) (nerve.edgeMk_id X)).trans (Edge.map_id _ _)
  exact isLocalObject_of_retract (hX ▸ h.map G) hY

/-- **The extensions by complexes with homology bounded below are local** for an edge for which
the extensions by connective complexes are. -/
theorem isLocalObject_toAlgebras {a b : (commutativeAlgebras (vectProj k) : SSet.{u + 1}) _⦋0⦌}
    {e : Edge a b} (hb : IsLocalObject {e.edge} b)
    (hc : ∀ T : SemifreeModule (groundAlgebra k).obj, (∀ i < 0, T.toDGModule.HomologyVanishes i) →
      IsLocalObject {e.edge} ((toAlgebras k).app _ (nerveEquiv.symm T))) (n : ℕ) :
    ∀ T : SemifreeModule (groundAlgebra k).obj,
      (∀ i < -(n : ℤ), T.toDGModule.HomologyVanishes i) →
        IsLocalObject {e.edge} ((toAlgebras k).app _ (nerveEquiv.symm T)) := by
  have := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (vectProj k)) := quasicategory_commutativeAlgebras
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    intro T hT
    obtain ⟨q, hq⟩ := exists_isCellQuotient_coneIncl (𝟙 T.toDGModule)
    have hP := ih (T.shift 1) fun i hi => by
      obtain ⟨f⟩ := DGModule.nonempty_homology_shift_equiv (A := groundAlgebra k) T
        (show i - 1 + 1 = i by ring)
      have := (DGModule.homologyVanishes_iff_subsingleton (i - 1)).1
        (hT (i - 1) (by push_cast; omega))
      exact (DGModule.homologyVanishes_iff_subsingleton i).2 f.symm.injective.subsingleton
    have hK := hc (cone (𝟙 T.toDGModule)) fun i _ => homologyVanishes_cone_of_bijOn _
        (quasiIsomorphisms_id _ i).1 (quasiIsomorphisms_id _ (i - 1)).2
    have hZ : ∀ s t : Fin 2, (s, t) ≠ (0, 0) → IsLocalObject {e.edge}
        ((nerveSquare (fibreSquare hq.incl_comp_proj) ≫ toAlgebras k).app _
          (unitSquareVertex s t)) := fun s t hst => by
      refine (congrArg (fun v => IsLocalObject {e.edge} ((toAlgebras k).app _ v))
        (nerveSquare_app_vertex _ s t)).mpr ?_
      fin_cases s <;> fin_cases t
      exacts [absurd rfl hst, hK, hK, hP]
    have hsum := isLocalObject_of_isFinalCone hb (ι₀_cospanCollapse_comp _)
      (isFinalCone_nerveSquare_toAlgebras hq) fun c => by
        obtain ⟨s, t, hst, hc⟩ := cospanCollapse_vertex_ne c
        have := hZ s t hst
        rw [← hc] at this
        exact this
    let T' : SemifreeModuleCat (groundAlgebra k).obj := T
    let S : SemifreeModuleCat (groundAlgebra k).obj :=
      sigma (cylinderEnds T (cone (𝟙 T.toDGModule)))
    let c := sumBicone T (cone (𝟙 T.toDGModule))
    let r : Retract T' S := ⟨InducedCategory.homMk c.inl, InducedCategory.homMk c.fst,
      InducedCategory.hom_ext c.inl_fst⟩
    exact isLocalObject_app_of_retract (toAlgebras k) r hsum

end ComplementaryLemmas.CoaffineStack
