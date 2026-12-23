import Canon.Lemmas.ComplementaryLemmas.Isotopy.ComponentFunctions
import Canon.Lemmas.ComplementaryLemmas.Isotopy.HomotopyCategory
import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement
import Canon.Lemmas.SimplicialPresheaf.Cotensor
import Canon.Lemmas.SimplicialPresheaf.SheafDescent

/-!
# Families with empty total space

A geometric structure with isotopies may be changed to have one point over the families with empty
total space. A local structure does not notice this, up to objectwise weak equivalence, because the
empty family covers these families.
-/

open CategoryTheory Limits Opposite StructuredManifoldSite StructuredManifoldSite.Sanity
open StructuredManifoldSite.GeometricStructureBar

noncomputable section

namespace ComplementaryLemmas

/-- The simplicial set of functions from a proposition: the given one or a point. -/
def powerProp (P : Prop) : SSet.{0} ⥤ SSet.{0} where
  obj K :=
    { obj n := P → K.obj n
      map θ := ↾fun s h => K.map θ (s h)
      map_id n := by ext s h; exact K.map_id_apply _ _
      map_comp a b := by ext s h; exact K.map_comp_apply _ _ _ }
  map f :=
    { app n := ↾fun s h => f.app n (s h)
      naturality n m θ := by ext s h; exact NatTrans.naturality_apply f θ (s h) }

/-- Functions from a proposition, seen as functions from a weaker one. -/
def powerPropMap {P P' : Prop} (h : P' → P) {K K' : SSet.{0}} (f : K ⟶ K') :
    (powerProp P).obj K ⟶ (powerProp P').obj K' where
  app n := ↾fun s h' => f.app n (s (h h'))
  naturality n m θ := by ext s; funext h'; exact NatTrans.naturality_apply f θ (s (h h'))

/-- A simplicial set in the functions to it. -/
def toPowerProp (P : Prop) (K : SSet.{0}) : K ⟶ (powerProp P).obj K where
  app n := ↾fun s _ => s

variable {d : ℕ} {j : manSite.CartesianEmbedding}

/-- A family of maps shows that its target has a nonempty total space if its source has one. -/
theorem nonempty_space {X Y : manSite.FEmb d} {L : CartesianSpace}
    (φ : FEmb.BarPoint X Y (j.obj L)) : Nonempty (space X) → Nonempty (space Y) :=
  Nonempty.map (slice φ (basePoint j L))

/-- The geometric structure changed to have one point over the families with empty total space. -/
def collapse : GeometricStructureBar manSite d j ⥤ GeometricStructureBar manSite d j where
  obj E :=
    { obj X := E.obj X ⋙ powerProp (Nonempty (space X))
      act φ := powerPropMap (nonempty_space φ) (E.act φ)
      act_restrict a φ := by
        ext n s
        refine funext fun h => ?_
        exact congrArg (fun f => f.app n (s (nonempty_space φ h))) (E.act_restrict a φ)
      act_id X L := by
        ext n s
        refine funext fun h => ?_
        exact congrArg (fun f => f.app n (s h)) (E.act_id X L)
      act_comp φ ψ := by
        ext n s
        refine funext fun h => ?_
        exact congrArg (fun f => f.app n (s (nonempty_space (φ.comp ψ) h))) (E.act_comp φ ψ) }
  map f :=
    { app X := Functor.whiskerRight (f.app X) (powerProp _)
      comm φ := by
        ext n s
        refine funext fun h => ?_
        exact congrArg (fun f => f.app n (s (nonempty_space φ h))) (f.comm φ) }

/-- The map to the changed structure. -/
def toCollapse : 𝟭 (GeometricStructureBar manSite d j) ⟶ collapse where
  app E := { app X := { app L := toPowerProp _ _ }
             comm _ := rfl }

open SSet.KanHomotopy SSet.MappingSpace SimplicialPresheaf DiscretePresheaf

/-- The mapping spaces out of isomorphic presheaves are isomorphic. -/
theorem isIso_mappingSpacePrecomp {J : Type} [SmallCategory J] {A B : J ⥤ SSet.{0}} (f : A ⟶ B)
    [IsIso f] (Z : J ⥤ SSet.{0}) : IsIso (SimplicialPresheaf.mappingSpacePrecomp f Z) :=
  ⟨SimplicialPresheaf.mappingSpacePrecomp (inv f) Z,
    by rw [← mappingSpacePrecomp_comp, IsIso.inv_hom_id, mappingSpacePrecomp_id],
    by rw [← mappingSpacePrecomp_comp, IsIso.hom_inv_id, mappingSpacePrecomp_id]⟩

/-- A sheaf has a contractible value at a family with empty total space. -/
theorem weakEquivalences_of_isEmpty {P : (manSite.FEmb d)ᵒᵖ ⥤ SSet.{0}}
    (hP : IsInfinitySheaf (FEmb.precoverage manSite d) P) (X : manSite.FEmb d)
    (hX : IsEmpty (space X)) :
    SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (P.obj (op X))) := by
  obtain ⟨R, q, -, hq, hR⟩ := ComparisonTheorems.InjectiveReplacement.exists_injectiveFibrations P
  have hc : (⊥ : Presieve X) ∈ (FEmb.precoverage manSite d).coverings X :=
    ⟨fun _ _ h => h.elim, generate_mem_topology _
      (fun _ _ h => by obtain ⟨h⟩ := h; exact h.elim) fun x => (hX.false x).elim⟩
  let f := fun i : (⊥ : Presieve X).uncurry => i.1.2
  have hf : SSet.weakEquivalences (mappingSpacePrecomp (Presheaf.cechNerveAugmentation f) R) :=
    hP R q hq hR X ⊥ hc
  have : IsEmpty (⊥ : Presieve X).uncurry := ⟨fun i => i.2.elim⟩
  have h₁ : IsIso (initial.to (Presheaf.cechNerve f)) := by
    have (W : (manSite.FEmb d)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
        IsIso (((initial.to (Presheaf.cechNerve f)).app W).app n) :=
      (isIso_iff_bijective _).2 ⟨fun a => (isEmpty_initial_obj W n).elim a,
        fun b => (isEmpty_cechNerve f W n).elim b⟩
    have (W : (manSite.FEmb d)ᵒᵖ) : IsIso ((initial.to (Presheaf.cechNerve f)).app W) :=
      NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  let e : ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj X)).flip ⟶
      discreteCoyoneda (op X) :=
    { app W := { app n := ↾fun g => g.op } }
  have h₂ : IsIso e := by
    have (W : (manSite.FEmb d)ᵒᵖ) (n : SimplexCategoryᵒᵖ) : IsIso ((e.app W).app n) :=
      (isIso_iff_bijective _).2 Quiver.Hom.opEquiv.bijective
    have (W : (manSite.FEmb d)ᵒᵖ) : IsIso (e.app W) := NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have h₃ : SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
      (initial.to (discreteCoyoneda (op X))) R) := by
    rw [initial.hom_ext (initial.to _) (initial.to _ ≫ Presheaf.cechNerveAugmentation f ≫ e),
      mappingSpacePrecomp_comp, mappingSpacePrecomp_comp]
    have := isIso_mappingSpacePrecomp (initial.to (Presheaf.cechNerve f)) R
    have := isIso_mappingSpacePrecomp e R
    exact weakEquivalences_comp (weakEquivalences_comp (weakEquivalences_isIso _) hf)
      (weakEquivalences_isIso _)
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
    (q.app (op X) ≫ SSet.stdSimplex.isTerminalObj₀.from _)]
  exact weakEquivalences_comp (hq _) ((weakEquivalences_mappingSpacePrecomp_initial_iff _ _).1 h₃)

/-- Isomorphisms of smooth simplicial sets are weak equivalences. -/
theorem smooth_weakEquivalences_isIso {K K' : SmoothSSet.{0}} (f : K ⟶ K') [IsIso f] :
    SmoothSSet.weakEquivalences f :=
  weakEquivalences_isIso (SmoothSSet.singular.map f)

/-- A map of smooth simplicial sets that is bijective on all simplices is an isomorphism. -/
theorem smooth_isIso {K K' : SmoothSSet.{0}} (f : K ⟶ K')
    (h : ∀ L n, Function.Bijective ((f.app L).app n)) : IsIso f := by
  have (L : CartesianSpaceᵒᵖ) : IsIso (f.app L) := by
    have (n : SimplexCategoryᵒᵖ) : IsIso ((f.app L).app n) := (isIso_iff_bijective _).2 (h L n)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

variable (E : GeometricStructureBar manSite d j) {X : manSite.FEmb d}

/-- Nothing changes over the families with nonempty total space. -/
theorem isIso_toCollapse (hX : Nonempty (space X)) : IsIso ((toCollapse.app E).app X) :=
  smooth_isIso _ fun _ _ => ⟨fun _ _ h => congrFun h hX, fun s => ⟨s hX, rfl⟩⟩

/-- Over a family with empty total space the changed structure has one point. -/
theorem existsUnique_collapse (hX : IsEmpty (space X)) (L : CartesianSpaceᵒᵖ)
    (n : SimplexCategoryᵒᵖ) : ∃! _s : (((collapse.obj E).obj X).obj L).obj n, True :=
  ⟨fun h => (hX.false h.some).elim, trivial, fun _ _ => funext fun h => (hX.false h.some).elim⟩

/-- Changing the structures respects objectwise weak equivalences. -/
theorem collapse_objectwise : objectwiseWeakEquivalences manSite d j ≤
    (objectwiseWeakEquivalences manSite d j).inverseImage collapse := by
  intro A B q hq X
  by_cases hX : Nonempty (space X)
  · have := isIso_toCollapse A hX
    have := isIso_toCollapse B hX
    have e : (collapse.map q).app X =
        inv ((toCollapse.app A).app X) ≫ q.app X ≫ (toCollapse.app B).app X := by
      rw [IsIso.eq_inv_comp]
      rfl
    rw [e]
    change SSet.weakEquivalences (SmoothSSet.singular.map _)
    rw [Functor.map_comp, Functor.map_comp]
    exact weakEquivalences_comp (weakEquivalences_isIso _)
      (weakEquivalences_comp (hq X) (weakEquivalences_isIso _))
  · have hX := not_nonempty_iff.1 hX
    have : IsIso ((collapse.map q).app X) := smooth_isIso _ fun L n =>
      ⟨fun s t _ => (existsUnique_collapse A hX L n).unique trivial trivial, fun t =>
        ⟨(existsUnique_collapse A hX L n).choose,
          (existsUnique_collapse B hX L n).unique trivial trivial⟩⟩
    exact smooth_weakEquivalences_isIso _

/-- A local structure does not notice the change. -/
theorem toCollapse_objectwise {Z : GeometricStructureBar manSite d j} (hZ : Z.IsLocal) :
    objectwiseWeakEquivalences manSite d j (toCollapse.app Z) := by
  intro X
  by_cases hX : Nonempty (space X)
  · have := isIso_toCollapse Z hX
    exact smooth_weakEquivalences_isIso _
  · have hX := not_nonempty_iff.1 hX
    have h := weakEquivalences_of_isEmpty hZ.2 X hX
    let T := SmoothSSet.singular.obj ((collapse.obj Z).obj X)
    have : IsIso (SSet.stdSimplex.isTerminalObj₀.from T) := by
      have (n : SimplexCategoryᵒᵖ) : IsIso ((SSet.stdSimplex.isTerminalObj₀.from T).app n) :=
        (isIso_iff_bijective _).2
          ⟨fun s t _ => (existsUnique_collapse Z hX _ n).unique trivial trivial, fun t =>
            ⟨(existsUnique_collapse Z hX _ n).choose, SSet.stdSimplex.objEquiv.injective
              (SimplexCategory.isTerminalZero.hom_ext _ _)⟩⟩
      exact NatIso.isIso_of_isIso_app _
    have e : SmoothSSet.singular.map ((toCollapse.app Z).app X) =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ inv (SSet.stdSimplex.isTerminalObj₀.from T) := by
      rw [IsIso.eq_comp_inv]
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    change SSet.weakEquivalences (SmoothSSet.singular.map _)
    rw [e]
    exact weakEquivalences_comp h (weakEquivalences_isIso _)

end ComplementaryLemmas
