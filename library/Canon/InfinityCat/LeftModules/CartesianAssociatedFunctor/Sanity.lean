import Canon.InfinityCat.LeftModules.CartesianAssociatedFunctor
import Canon.InfinityCat.LeftModules.Sanity
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.BaseIso
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianComparison
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.OrderedAction
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Sections
import Canon.Lemmas.FurtherNotions.ModuleTensor.SectionsAlong
import Canon.Lemmas.StatementNotions.LeftModules.CartesianRestriction
import Canon.Lemmas.StatementNotions.LeftModules.LeastLift

/-!
# Tests for functors associated to a Cartesian fibration

Over the 1-simplex the notion is Lurie's. A Cartesian fibration has an associated functor for any
two equivalences into the fibres, and the associated functors are exactly those naturally
equivalent to it (Lurie, Proposition 5.2.1.4). Every functor is associated to some Cartesian
fibration, and equivalent fibrations have the same associated functors (Proposition 5.2.1.3). An
associated functor sends an object over the target to the source of a Cartesian edge over the
given edge and is associated to the opposite map in the sense of coCartesian fibrations; the
identity is associated to a degenerate edge. For the modules over algebras these are the
restrictions of scalars, with the inclusion of modules over `⊤` among those over `1` as example; a
functor to the least lift, or one that shrinks the underlying object, is not associated.
-/

namespace InfinityCat.CartesianAssociatedFunctorSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open StatementNotions

variable {X S C D : SSet.{u}} {p : X ⟶ S} {s t : S _⦋0⦌} {f : Edge s t}

/-- Value: an object `d` of `D` goes to an object whose image in the fibre over the source is the
source of a Cartesian edge over the given edge, with the image of `d` as target. -/
theorem exists_edge {g : D ⟶ C} {h₀ : C ⟶ (fibre p s : SSet.{u})}
    {h₁ : D ⟶ (fibre p t : SSet.{u})} (hg : IsCartesianAssociatedFunctor p f g h₀ h₁)
    (d : D _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = (h₀.app _ (g.app _ d)).1 ∧ X.δ 0 e = (h₁.app _ d).1 ∧
      p.app _ e = f.edge ∧ SSet.IsCartesianEdge p e := by
  obtain ⟨-, -, σ, hp, hσ₀, hσ₁, hc⟩ := hg
  refine ⟨SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ σ), ?_, ?_, ?_,
    (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hc d)⟩
  · rw [δ_one_component, hσ₀]
    rfl
  · rw [δ_zero_component, hσ₁]
    rfl
  · rw [← component_comp, hp, component_snd_yonedaEquiv_symm]

/-- Property: every object of the fibre over the target is the target of a Cartesian edge over the
given edge that starts at a value of the functor. -/
theorem exists_edge_to [Quasicategory S] [InnerFibration p] {g : D ⟶ C}
    {h₀ : C ⟶ (fibre p s : SSet.{u})} {h₁ : D ⟶ (fibre p t : SSet.{u})}
    (hg : IsCartesianAssociatedFunctor p f g h₀ h₁) (x : (fibre p t : SSet.{u}) _⦋0⦌) :
    ∃ (d : D _⦋0⦌) (e : X _⦋1⦌), X.δ 1 e = (h₀.app _ (g.app _ d)).1 ∧ X.δ 0 e = x.1 ∧
      p.app _ e = f.edge ∧ SSet.IsCartesianEdge p e := by
  obtain ⟨-, -, k, -, η, η₀, η₁, hη⟩ := hg.2.1
  obtain ⟨e, he₁, he₀, hep, hec⟩ := exists_edge hg (k.app _ x)
  let b := SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η)
  have hb₁ : (fibre p t : SSet.{u}).δ 1 b = h₁.app _ (k.app _ x) := by
    rw [δ_one_component, η₀]
    rfl
  have hb₀ : (fibre p t : SSet.{u}).δ 0 b = x := by
    rw [δ_zero_component, η₁]
    rfl
  have hbc : SSet.IsCartesianEdge p b.1 :=
    isCartesianEdge_of_isInvertibleEdge inferInstance _ ((hη x).map (fibre p t).ι)
  obtain ⟨u, hu₂, hu₀, hu⟩ := exists_triangle_over p e b.1
    (he₀.trans (congrArg Subtype.val hb₁).symm) (S.σ 1 f.edge)
    ((S.δ_comp_σ_succ_apply 1 f.edge).trans hep.symm)
    ((S.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl f.edge).trans
      ((congrArg (S.σ 0) f.tgt_eq).trans (app_edge_of_fibre b).symm))
  exact ⟨k.app _ x, X.δ 1 u,
    (X.δ_comp_δ_self_apply (i := 1) u).trans ((congrArg (X.δ 1) hu₂).trans he₁),
    (X.δ_comp_δ_self_apply (i := 0) u).symm.trans ((congrArg (X.δ 0) hu₀).trans
      (congrArg Subtype.val hb₀)),
    (δ_naturality_apply p 1 u).trans ((congrArg (S.δ 1) hu).trans (S.δ_comp_σ_self_apply 1 f.edge)),
    IsCartesianEdge.long_of_triangle inferInstance u (hu₀ ▸ hbc) (hu₂ ▸ hec)⟩

/-- The identity of a fibre is an equivalence. -/
theorem isEquivalence_id_fibre [InnerFibration p] (v : S _⦋0⦌) :
    IsEquivalence (𝟙 (fibre p v : SSet.{u})) :=
  have := quasicategory_fibre p v
  ⟨this, this, 𝟙 _, areNaturallyEquivalent_refl _, areNaturallyEquivalent_refl _⟩

/-- An invertible transformation in the fibre over `s` and a transformation over `f : s ⟶ t` with
Cartesian components that starts where the first ends have a composite over `f` with Cartesian
components. -/
theorem exists_composite [Quasicategory S] [InnerFibration p]
    (η : D ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})) (hη : IsInvertibleTransformation η)
    (σ : D ⊗ Δ[1] ⟶ X) (hσ : σ ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (h : ι₁ ≫ η ≫ (fibre p s).ι = ι₀ ≫ σ)
    (hc : ∀ d : D _⦋0⦌, SSet.IsCartesianEdge p
      (SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ σ))) :
    ∃ τ : D ⊗ Δ[1] ⟶ X, τ ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
      ι₀ ≫ τ = ι₀ ≫ η ≫ (fibre p s).ι ∧ ι₁ ≫ τ = ι₁ ≫ σ ∧
      ∀ d : D _⦋0⦌, SSet.IsCartesianEdge p
        (SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ τ)) := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  let e := SSet.yonedaEquiv.symm f.edge
  obtain ⟨θ, hθ₂, hθ₀, hθp⟩ := exists_prism_over (q := p) (η ≫ (fibre p s).ι) σ h
    (snd _ _ ≫ stdSimplex.σ 0 ≫ e)
    (by
      rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 2), edge_δ_two_σ_zero, const_comp,
        comp_const, yonedaEquiv_symm_app_zero, f.src_eq, Category.assoc, fibre_ι_comp, comp_const])
    (by
      rw [hσ, whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 0)]
      erw [CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := (0 : Fin 2))]
      rfl)
  refine ⟨D ◁ stdSimplex.δ 1 ≫ θ, ?_, ?_, ?_, fun d => ?_⟩
  · rw [Category.assoc, hθp, whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 1)]
    erw [CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := (0 : Fin 2))]
    rfl
  · rw [← hθ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ θ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ x i
    rfl
  · rw [← hθ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ θ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ x i
    rfl
  · let r : X _⦋2⦌ := SSet.yonedaEquiv (lift (const d) (𝟙 Δ[2]) ≫ θ)
    have face : ∀ i : Fin 3, X.δ i r =
        SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ D ◁ stdSimplex.δ i ≫ θ) := fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ d i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCartesianEdge.long_of_triangle (q := p) inferInstance r
      (by rw [face, hθ₀]; exact hc d)
      (by
        rw [face, hθ₂]
        exact isCartesianEdge_of_isInvertibleEdge (q := p) inferInstance _
          ((hη d).map (fibre p s).ι))
    rwa [face] at hlong

/-- Equivalences into the fibres only change an associated functor to match: with a functor `G`
associated to the edge between the fibres themselves, `g : D ⟶ C` is associated exactly when it
agrees with `G` through the equivalences, up to natural equivalence. -/
theorem iff_areNaturallyEquivalent [Quasicategory S] [InnerFibration p]
    {G : (fibre p t : SSet.{u}) ⟶ (fibre p s : SSet.{u})} (hG : IsCartesianAssociatedFunctor p f G)
    {h₀ : C ⟶ (fibre p s : SSet.{u})} {h₁ : D ⟶ (fibre p t : SSet.{u})} (e₀ : IsEquivalence h₀)
    (e₁ : IsEquivalence h₁) (g : D ⟶ C) :
    IsCartesianAssociatedFunctor p f g h₀ h₁ ↔ AreNaturallyEquivalent (g ≫ h₀) (h₁ ≫ G) := by
  obtain ⟨-, -, h, hp, hh₀, hh₁, hc⟩ := hG
  have hc' := fun d => (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hc d)
  constructor
  · rintro ⟨-, -, σ, hσ, hσ₀, hσ₁, hσc⟩
    obtain ⟨η, η₀, η₁, hη⟩ := exists_cartesian_comparison f G h hp hh₀ hh₁ hc' σ hσ h₁ hσ₁
      (g ≫ h₀) (by rw [hσ₀, Category.assoc])
    exact ⟨η, η₀, η₁, fun k => (hη k).2 ((isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hσc k))⟩
  · rintro ⟨η, η₀, η₁, hη⟩
    obtain ⟨τ, hτ, hτ₀, hτ₁, hτc⟩ := exists_composite (f := f) η hη (h₁ ▷ Δ[1] ≫ h)
      (by rw [Category.assoc, hp, whiskerRight_snd_assoc])
      (by
        rw [reassoc_of% η₁, ι₀_comp_assoc, hh₀]
        rfl)
      (fun d => by
        rw [lift_whiskerRight_assoc, const_comp]
        exact hc' _)
    refine ⟨e₀, e₁, τ, hτ, ?_, ?_, fun d => (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (hτc d)⟩
    · rw [hτ₀, reassoc_of% η₀]
    · rw [hτ₁, ι₁_comp_assoc, hh₁]
      rfl

/-- Property (Lurie, Proposition 5.2.1.4): for a Cartesian fibration and any two equivalences into
its fibres there is an associated functor, and the associated functors are exactly those naturally
equivalent to it. -/
theorem exists_unique_upTo_equivalence [Quasicategory S] (hp : IsCartesianFibration p)
    (f : Edge s t) {h₀ : C ⟶ (fibre p s : SSet.{u})} {h₁ : D ⟶ (fibre p t : SSet.{u})}
    (e₀ : IsEquivalence h₀) (e₁ : IsEquivalence h₁) :
    ∃ g : D ⟶ C, ∀ g' : D ⟶ C,
      IsCartesianAssociatedFunctor p f g' h₀ h₁ ↔ AreNaturallyEquivalent g' g := by
  have := hp.1
  have := quasicategory_fibre p s
  have := quasicategory_fibre p t
  obtain ⟨b, hb, hb₁, hbc⟩ := exists_cartesian_transport (q := p)
    (FurtherNotions.SectionsAlong.isCoCartesianFibration_op_of_isCartesianFibration hp)
    (fibre p t).ι (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (by rw [ι₁_snd_yonedaEquiv_symm, fibre_ι_comp, f.tgt_eq])
  have hG : IsCartesianAssociatedFunctor p f (Subcomplex.lift (ι₀ ≫ b) (range_le_fibre p s _
      (by rw [Category.assoc, hb, ι₀_snd_yonedaEquiv_symm, f.src_eq]))) :=
    ⟨isEquivalence_id_fibre s, isEquivalence_id_fibre t, b, hb, rfl, hb₁, hbc⟩
  obtain ⟨_, _, k, hk, hk'⟩ := id e₀
  generalize Subcomplex.lift _ _ = G at hG
  have := e₀.1
  refine ⟨h₁ ≫ G ≫ k, fun g' => (iff_areNaturallyEquivalent hG e₀ e₁ g').trans
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' := (hk.comp_left g').trans (h.comp_right k)
    simpa only [Category.comp_id, Category.assoc] using h'
  · have h' := (h.comp_right h₀).trans (hk'.comp_left (h₁ ≫ G))
    simpa only [Category.comp_id, Category.assoc] using h'

/-- Property: functors associated to the same equivalences are naturally equivalent. -/
theorem areNaturallyEquivalent [Quasicategory S] (hp : IsCartesianFibration p)
    {h₀ : C ⟶ (fibre p s : SSet.{u})} {h₁ : D ⟶ (fibre p t : SSet.{u})} {g g' : D ⟶ C}
    (hg : IsCartesianAssociatedFunctor p f g h₀ h₁)
    (hg' : IsCartesianAssociatedFunctor p f g' h₀ h₁) : AreNaturallyEquivalent g g' := by
  obtain ⟨G, hG⟩ := exists_unique_upTo_equivalence hp f hg.1 hg.2.1
  have := hg.1.1
  exact ((hG g).1 hg).trans ((hG g').1 hg').symm

/-- An associated functor is, between the opposite fibres, associated to the opposite map and
edge. -/
theorem isAssociatedFunctor_opposite {s t : S _⦋0⦌} {f : Edge s t}
    {G : (fibre p t : SSet.{u}) ⟶ (fibre p s : SSet.{u})}
    (hG : IsCartesianAssociatedFunctor p f G) :
    IsAssociatedFunctor (opFunctor.map p) (opEdge f)
      ((fibreOpIso p t).inv ≫ opFunctor.map G ≫ (fibreOpIso p s).hom) := by
  obtain ⟨-, -, h, hp, h₀, h₁, hc⟩ := hG
  rw [Category.id_comp] at h₀ h₁
  let i := fibreOpIso p t
  refine ⟨(i.inv ▷ Δ[1]) ≫ opCylinder _ ≫ opFunctor.map h, ⟨?_, fun y => ?_⟩, ?_, ?_⟩
  · simp only [Category.assoc, ← Functor.map_comp, hp]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg (fun g => S.map g f.edge) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))
  · let k := opObjEquiv (i.inv.app _ y)
    have hy : y = i.hom.app _ (opObjEquiv.symm k) :=
      (congrArg (fun φ => φ.app _ y) i.inv_hom_id).symm
    rw [hy]
    refine cast (congrArg (IsCoCartesianEdge (opFunctor.map p)) ?_) (hc k)
    exact congrArg (fun z => opObjEquiv.symm (h.app _ z)) (Prod.ext
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (fibre p t : SSet.{u}).map g.op k) (Subsingleton.elim _ _))
      (asOrderHom_injective fun l => by fin_cases l <;> rfl))
  · rw [reassoc_of% show ι₀ ≫ (i.inv ▷ Δ[1]) = i.inv ≫ ι₀ from ι₀_comp _,
      reassoc_of% ι₀_opCylinder, ← Functor.map_comp, h₁]
    rfl
  · rw [reassoc_of% show ι₁ ≫ (i.inv ▷ Δ[1]) = i.inv ≫ ι₁ from ι₁_comp _,
      reassoc_of% ι₁_opCylinder, ← Functor.map_comp, h₀, Functor.map_comp]
    simp only [Category.assoc]
    rfl

/-- The identity is associated to a degenerate edge. -/
theorem isCartesianAssociatedFunctor_id [Quasicategory S] [InnerFibration p] (s : S _⦋0⦌) :
    IsCartesianAssociatedFunctor p (Edge.id s) (𝟙 (fibre p s : SSet.{u})) := by
  have := quasicategory_of_innerFibration p
  refine ⟨isEquivalence_id_fibre s, isEquivalence_id_fibre s, fst _ _ ≫ (fibre p s).ι, ?_,
    by rw [ι₀_fst_assoc, Category.id_comp, Category.id_comp],
    by rw [ι₁_fst_assoc, Category.id_comp], fun x => ?_⟩
  · have e : SSet.yonedaEquiv.symm (Edge.id s).edge = SSet.const s := by
      rw [Equiv.symm_apply_eq, Edge.id_edge]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => S.map g.op s) (Subsingleton.elim
        (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    rw [Category.assoc, fibre_ι_comp, e, comp_const, comp_const]
  · rw [← isCartesianEdge_iff_isCoCartesianEdge_op, component_fst_comp]
    exact isCartesianEdge_of_isInvertibleEdge inferInstance (Edge.id _) (isInvertibleEdge_id _)

/-- Example: for a diagram of infinity-categories the opposite of the relative nerve of the opposite
infinity-categories has the values as fibres, and the functor at a morphism is associated to the
opposite edge.  The base may be replaced by an isomorphic one. -/
theorem exists_of_diagram {I : Type u} [SmallCategory I] (E : I ⥤ SSet.{u})
    [∀ i, Quasicategory (E.obj i)] {i j : I} (a : i ⟶ j) {T : SSet.{u}} (e : (nerve I).op ⟶ T)
    [IsIso e] {s t : T _⦋0⦌} (f : Edge s t)
    (hs : e.app _ (opObjEquiv.symm (Monadicity.objVertex j)) = s)
    (ht : e.app _ (opObjEquiv.symm (Monadicity.objVertex i)) = t)
    (hf : e.app _ (opObjEquiv.symm (Monadicity.homEdge a)) = f.edge) :
    ∃ h₀ h₁, IsIso h₀ ∧ IsIso h₁ ∧ IsCartesianAssociatedFunctor
      (opFunctor.map (Export.relativeNerve.proj (E ⋙ opFunctor)) ≫ e) f (E.map a) h₀ h₁ := by
  have fib : ∀ {k : I} {v : T _⦋0⦌}, e.app _ (opObjEquiv.symm (Monadicity.objVertex k)) = v →
      ∃ l : E.obj k ⟶ (fibre (opFunctor.map (Export.relativeNerve.proj (E ⋙ opFunctor)) ≫ e) v :
        SSet.{u}), IsIso l ∧ l ≫ (fibre _ v).ι = (opFibreIso E k).hom ≫ (fibre _ _).ι := by
    rintro k _ rfl
    rw [fibre_comp_of_isIso]
    exact ⟨_, inferInstance, rfl⟩
  let F := E ⋙ opFunctor
  let c : E.obj i ⟶ (F.obj i).op := opFunctorCompOpFunctorIso.inv.app (E.obj i)
  obtain ⟨h₀, i₀, hh₀⟩ := fib hs
  obtain ⟨h₁, i₁, hh₁⟩ := fib ht
  have hP₀ := Monadicity.ι₀_pushHom (F := F) a
  have hP₁ := Monadicity.ι₁_pushHom (F := F) a
  have hP := Monadicity.pushHom_proj (F := F) a
  have hPc := Monadicity.isCoCartesianEdge_pushHom (F := F) a fun i =>
    SSet.JoyalHorn.quasicategory_op (S := E.obj i)
  generalize Monadicity.pushHom F a = P at *
  refine ⟨h₀, h₁, i₀, i₁, isEquivalence_of_isIso h₀, isEquivalence_of_isIso h₁,
    c ▷ Δ[1] ≫ opCylinder (F.obj i) ≫ opFunctor.map P, ?_, ?_, ?_, fun d => ?_⟩
  · simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, hP, ← hf]
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine Eq.trans (congrArg (e.app n) ?_) (NatTrans.naturality_apply e
      (stdSimplex.objEquiv z.2).op (opObjEquiv.symm (Monadicity.homEdge a)))
    exact congrArg (fun g => (nerve I).map g (Monadicity.homEdge a)) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))
  · rw [hh₀, ι₀_comp_assoc, reassoc_of% ι₀_opCylinder, ← Functor.map_comp, hP₁, Functor.map_comp,
      ← Category.assoc]
    rfl
  · rw [hh₁, ι₁_comp_assoc, reassoc_of% ι₁_opCylinder, ← Functor.map_comp, hP₀]
    rfl
  · rw [← isCartesianEdge_iff_isCoCartesianEdge_op]
    refine cast (congrArg (SSet.IsCartesianEdge _) ?_) (isCartesianEdge_comp_iso _ e
      (isCartesianEdge_op_of_isCoCartesianEdge (hPc (opObjEquiv.symm d))))
    exact congrArg (fun z => opObjEquiv.symm (P.app _ z)) (Prod.ext
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (E.obj i).map g.op d) (Subsingleton.elim _ _))
      (asOrderHom_injective fun l => by fin_cases l <;> rfl))

/-- Non-example: the functor to the least object over `0` is not associated, although the edge
from it to the object over `1` is coCartesian. -/
theorem not_isCartesianAssociatedFunctor_least :
    ¬ IsCartesianAssociatedFunctor LeastLift.proj LeastLift.base (SSet.const LeastLift.least) := by
  intro hG
  obtain ⟨e, h₁, h₀, -, he⟩ := exists_edge hG LeastLift.top
  rw [const_app_vertex] at h₁
  exact LeastLift.not_isCartesianEdge h₁ h₀ he

section Interval

/-- The non-degenerate edge of the 1-simplex. -/
noncomputable abbrev intervalEdge : Edge (X := (Δ[1] : SSet.{u}))
    (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- Over the 1-simplex this is Lurie's Definition 5.2.1.1: some map over the 1-simplex restricts to
`h₁` at `1` and to `g` followed by `h₀` at `0` and has a Cartesian edge at each object. -/
theorem intervalEdge_iff {p : X ⟶ Δ[1]} (g : D ⟶ C)
    (h₀ : C ⟶ (fibre p (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}))
    (h₁ : D ⟶ (fibre p (stdSimplex.obj₀Equiv.symm 1) : SSet.{u}))
    (e₀ : IsEquivalence h₀) (e₁ : IsEquivalence h₁) :
    IsCartesianAssociatedFunctor p intervalEdge g h₀ h₁ ↔
      ∃ σ : D ⊗ Δ[1] ⟶ X, σ ≫ p = snd _ _ ∧ ι₁ ≫ σ = h₁ ≫ (fibre p _).ι ∧
        ι₀ ≫ σ = g ≫ h₀ ≫ (fibre p _).ι ∧
        ∀ d, SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (const d) (𝟙 Δ[1]) ≫ σ)) := by
  simp only [IsCartesianAssociatedFunctor, intervalEdge, Edge.mk_edge, Equiv.symm_apply_apply,
    Category.comp_id, isCartesianEdge_iff_isCoCartesianEdge_op, e₀, e₁, true_and]
  exact exists_congr fun _ => and_congr_right fun _ => and_left_comm

/-- Example (Lurie, Proposition 5.2.1.3 (1)): every functor `D ⟶ C` is associated to a Cartesian
fibration over the 1-simplex with fibres isomorphic to `C` over `0` and to `D` over `1`. -/
theorem exists_isCartesianFibration [Quasicategory C] [Quasicategory D] (g : D ⟶ C) :
    ∃ (M : SSet.{u}) (p : M ⟶ Δ[1]) (h₀ : C ⟶ (fibre p (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}))
      (h₁ : D ⟶ (fibre p (stdSimplex.obj₀Equiv.symm 1) : SSet.{u})),
      IsCartesianFibration p ∧ IsIso h₀ ∧ IsIso h₁ ∧
        IsCartesianAssociatedFunctor p intervalEdge g h₀ h₁ := by
  let E : ULift.{u} (Fin 2) ⥤ SSet.{u} :=
    Monotone.functor (f := ULift.down) (fun _ _ h => h) ⋙ ComposableArrows.mk₁ g
  have hE : ∀ i, Quasicategory (E.obj i) := by
    rintro ⟨i⟩
    fin_cases i
    · exact ‹Quasicategory D›
    · exact ‹Quasicategory C›
  let e := opFunctor.map (stdSimplex.isoNerve.{u} 1).inv ≫ (stdSimplex.opIso ⦋1⦌).hom
  obtain ⟨h₀, h₁, i₀, i₁, h⟩ := exists_of_diagram E (i := ⟨0⟩) (j := ⟨1⟩) (homOfLE (Fin.zero_le _))
    e intervalEdge rfl rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  refine ⟨_, _, h₀, h₁, ?_, i₀, i₁, h⟩
  have hq := Monadicity.isCoCartesianFibration_proj_comp (F := E ⋙ opFunctor)
    (fun i => SSet.JoyalHorn.quasicategory_op (S := E.obj i)) (𝟙 _)
  rw [Category.comp_id] at hq
  have := hq.1
  have := SSet.JoyalHorn.innerFibration_op (F := Export.relativeNerve.proj (E ⋙ opFunctor))
  have : InnerFibration (opFunctor.map (Export.relativeNerve.proj (E ⋙ opFunctor)) ≫ e) :=
    ⟨innerFibrations.comp_mem _ _ this.mem (MorphismProperty.of_isIso _ e)⟩
  refine isCartesianFibration_of_isCoCartesianFibration_op (hq.of_isPullback
    (t := opFunctorCompOpFunctorIso.hom.app _)
    (g := inv (opFunctor.map e) ≫ opFunctorCompOpFunctorIso.hom.app _) (.of_horiz_isIso ⟨?_⟩))
  rw [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (opFunctorCompOpFunctorIso.hom.naturality _).symm

/-- Over the 1-simplex an equivalence keeps Cartesian edges. -/
theorem isCartesianEdge_app_of_isEquivalence {p : X ⟶ Δ[1]} {q : S ⟶ Δ[1]} {k : X ⟶ S}
    (hk : IsEquivalence k) (h : k ≫ q = p) {e : X _⦋1⦌} (he : SSet.IsCartesianEdge p e) :
    SSet.IsCartesianEdge q (k.app _ e) := by
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he ⊢
  let φ := (stdSimplex.opIso ⦋1⦌).hom ≫ (stdSimplex.isoNerve.{u} 1).hom
  have h' : opFunctor.map p ≫ φ = opFunctor.map k ≫ opFunctor.map q ≫ φ := by
    rw [← h, Functor.map_comp, Category.assoc]
  have := Monadicity.isCoCartesianEdge_comp_iso (inv φ) (hk.op.isCoCartesianEdge_app
    (p := opFunctor.map q ≫ φ) (p' := opFunctor.map p ≫ φ)
    (fun x => eqToIso (congrArg (fun m => nerveEquiv (m.app _ x)) h'))
    (fun _ => Subsingleton.elim _ _) (Monadicity.isCoCartesianEdge_comp_iso φ he))
  rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this

/-- Property (Lurie, Proposition 5.2.1.3 (2)): equivalent Cartesian fibrations over the 1-simplex
have the same associated functors. -/
theorem iff_of_isEquivalence {M N : SSet.{u}} {p : M ⟶ Δ[1]} {q : N ⟶ Δ[1]}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) {k : M ⟶ N} (hk : IsEquivalence k)
    (h : k ≫ q = p) {s t : (Δ[1] : SSet.{u}) _⦋0⦌} (f : Edge s t)
    {h₀ : C ⟶ (fibre p s : SSet.{u})} {h₁ : D ⟶ (fibre p t : SSet.{u})}
    {k₀ : C ⟶ (fibre q s : SSet.{u})} {k₁ : D ⟶ (fibre q t : SSet.{u})}
    (w₀ : h₀ ≫ (fibre p s).ι ≫ k = k₀ ≫ (fibre q s).ι)
    (w₁ : h₁ ≫ (fibre p t).ι ≫ k = k₁ ≫ (fibre q t).ι) (e₀ : IsEquivalence h₀)
    (e₁ : IsEquivalence h₁) (e₀' : IsEquivalence k₀) (e₁' : IsEquivalence k₁) (g : D ⟶ C) :
    IsCartesianAssociatedFunctor q f g k₀ k₁ ↔ IsCartesianAssociatedFunctor p f g h₀ h₁ := by
  have key : ∀ g, IsCartesianAssociatedFunctor p f g h₀ h₁ →
      IsCartesianAssociatedFunctor q f g k₀ k₁ := by
    rintro g ⟨-, -, σ, hσ, hσ₀, hσ₁, hc⟩
    refine ⟨e₀', e₁', σ ≫ k, by rw [Category.assoc, h, hσ],
      by rw [reassoc_of% hσ₀, w₀], by rw [reassoc_of% hσ₁, w₁], fun d => ?_⟩
    rw [← isCartesianEdge_iff_isCoCartesianEdge_op, component_comp]
    exact isCartesianEdge_app_of_isEquivalence hk h
      ((isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hc d))
  refine ⟨fun hg => ?_, key g⟩
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  obtain ⟨G, hG⟩ := exists_unique_upTo_equivalence hp f e₀ e₁
  have := e₀.1
  exact (hG g).2 (areNaturallyEquivalent hq hg (key G ((hG G).2 (areNaturallyEquivalent_refl G))))

/-- Property (Lurie, Proposition 5.2.1.3 (2)): the same over the edge from 0 to 1. -/
theorem iff_of_isEquivalence_intervalEdge {M N : SSet.{u}} {p : M ⟶ Δ[1]} {q : N ⟶ Δ[1]}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) {k : M ⟶ N} (hk : IsEquivalence k)
    (h : k ≫ q = p) {h₀ : C ⟶ (fibre p (stdSimplex.obj₀Equiv.symm 0) : SSet.{u})}
    {h₁ : D ⟶ (fibre p (stdSimplex.obj₀Equiv.symm 1) : SSet.{u})}
    {k₀ : C ⟶ (fibre q (stdSimplex.obj₀Equiv.symm 0) : SSet.{u})}
    {k₁ : D ⟶ (fibre q (stdSimplex.obj₀Equiv.symm 1) : SSet.{u})}
    (w₀ : h₀ ≫ (fibre p _).ι ≫ k = k₀ ≫ (fibre q _).ι)
    (w₁ : h₁ ≫ (fibre p _).ι ≫ k = k₁ ≫ (fibre q _).ι) (e₀ : IsEquivalence h₀)
    (e₁ : IsEquivalence h₁) (e₀' : IsEquivalence k₀) (e₁' : IsEquivalence k₁) (g : D ⟶ C) :
    IsCartesianAssociatedFunctor q intervalEdge g k₀ k₁ ↔
      IsCartesianAssociatedFunctor p intervalEdge g h₀ h₁ :=
  iff_of_isEquivalence hp hq hk h intervalEdge w₀ w₁ e₀ e₁ e₀' e₁' g

end Interval

section Modules

variable {A M : SSet.{u}} {q : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- For modules over algebras the associated functors are the restrictions of scalars. -/
theorem iff_isRestrictionOfScalars (hr : IsLeftTensored q r) {a b : (algebraObjects q) _⦋0⦌}
    {f : Edge a b} {G : leftModulesOver q r b ⟶ leftModulesOver q r a} :
    IsCartesianAssociatedFunctor (leftModulesToAlgebras q r) f G ↔ IsRestrictionOfScalars f G :=
  isCartesianAssociatedFunctor_iff hr

/-- Every morphism of algebras in a left-tensored infinity-category has an associated functor. -/
theorem exists_of_isLeftTensored (hr : IsLeftTensored q r) {a b : (algebraObjects q) _⦋0⦌}
    (f : Edge a b) : ∃ G, IsCartesianAssociatedFunctor (leftModulesToAlgebras q r) f G := by
  obtain ⟨G, hG⟩ := hr.exists_isRestrictionOfScalars f
  exact ⟨G, (isCartesianAssociatedFunctor_iff hr).2 hG⟩

end Modules

/-- Example: along the morphism of algebras `1 ≤ ⊤` of the extended natural numbers some functor
is associated that keeps the underlying elements of the modules `0` and `⊤`. -/
theorem exists_restriction_enat :
    ∃ (f : Edge (OrderedAction.algebraVertex (1 : ℕ∞) le_rfl (mul_one _).le)
        (OrderedAction.algebraVertex ⊤ le_top le_top))
      (R : leftModulesOver (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
          (OrderedAction.algebraVertex ⊤ le_top le_top) ⟶
        leftModulesOver (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
          (OrderedAction.algebraVertex 1 le_rfl (mul_one _).le)),
      IsCartesianAssociatedFunctor
          (leftModulesToAlgebras (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)) f R ∧
        R ≫ leftModulesForget (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
            (OrderedAction.algebraVertex 1 le_rfl (mul_one _).le) =
          leftModulesForget (MonoidBar.orderedBarProj ℕ∞) (OrderedAction.proj ℕ∞ ℕ∞)
            (OrderedAction.algebraVertex ⊤ le_top le_top) := by
  obtain ⟨f, R, hR, h⟩ := LeftModulesSanity.exists_restriction_enat.2
  exact ⟨f, R, (isCartesianAssociatedFunctor_iff (OrderedAction.isLeftTensored _ _)).2 hR, h⟩

/-- Non-example: in the extended natural numbers with addition the constant functor at the module
`0` over the unit has a transformation to the inclusion over `1 ≤ ⊤` and is not associated. -/
theorem exists_not_associated :
    ∃ (A M : SSet.{0}) (p : A ⟶ NDelta.{0} 1) (r : M ⟶ A) (α β : (algebraObjects p) _⦋0⦌)
      (f : Edge α β) (F : leftModulesOver p r β ⟶ leftModulesOver p r α),
      (∃ h : leftModulesOver p r β ⊗ Δ[1] ⟶ (leftModules p r : SSet.{0}),
        h ≫ leftModulesToAlgebras p r = snd _ Δ[1] ≫ SSet.yonedaEquiv.symm f.edge ∧
          ι₀ ≫ h = F ≫ (fibre (leftModulesToAlgebras p r) α).ι ∧
          ι₁ ≫ h = (fibre (leftModulesToAlgebras p r) β).ι) ∧
        ¬ IsCartesianAssociatedFunctor (leftModulesToAlgebras p r) f F := by
  let b : Multiplicative ℕ∞ := Multiplicative.ofAdd ⊤
  obtain ⟨h, h'⟩ := LeftModulesSanity.exists_not_isRestrictionOfScalars_of_lt (a := 1) (b := b)
    (x := Multiplicative.ofAdd 0) (y := b)
    le_rfl (mul_one _).le (one_smul _ _).le (le_top (α := ℕ∞)) (le_top (α := ℕ∞))
    (le_top (α := ℕ∞)) (le_top (α := ℕ∞)) (le_top (α := ℕ∞)) (by decide)
    LeftModulesSanity.eq_top_of_top_smul_le
  exact ⟨_, _, _, _, _, _, _, _, h,
    fun hF => h' ((isCartesianAssociatedFunctor_iff (OrderedAction.isLeftTensored _ _)).1 hF)⟩

end InfinityCat.CartesianAssociatedFunctorSanity
