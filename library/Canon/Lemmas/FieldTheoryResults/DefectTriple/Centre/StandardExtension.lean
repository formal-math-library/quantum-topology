/-
Actions on standard families from actions without the pushforward.
-/
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.FinalOverZero
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionSections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictionExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StandardCylinder
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StandardSections

/-!
# Actions on standard families are actions without the pushforward

Families of actions without the pushforward extend to families of actions on standard families:
the pair is pushed to the algebra colour and the module colour to the empty family, which gives
the free chains of the shape of an action; the remaining free chains end at the empty family,
whose values are final over pointed sets; and the free chains are inner anodyne in the nerve.  So
restriction is a trivial fibration (Lurie, *Higher algebra*, 5.3.1).

## Main results

* `FieldTheoryResults.DefectTriple.hasExtensions_standard`.
* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_standardActions`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization InfinityCat.NullSplit

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Maps on two simplicial sets that cover a third and agree where they meet descend to it. -/
theorem exists_desc_of_cover {X₁ X₂ U V : SSet.{u}} (a₁ : X₁ ⟶ U) (a₂ : X₂ ⟶ U) (f₁ : X₁ ⟶ V)
    (f₂ : X₂ ⟶ V) (hcover : ∀ d y, (∃ x, a₁.app d x = y) ∨ ∃ x, a₂.app d x = y)
    (h₁₁ : ∀ d x x', a₁.app d x = a₁.app d x' → f₁.app d x = f₁.app d x')
    (h₁₂ : ∀ d x x', a₁.app d x = a₂.app d x' → f₁.app d x = f₂.app d x')
    (h₂₂ : ∀ d x x', a₂.app d x = a₂.app d x' → f₂.app d x = f₂.app d x') :
    ∃ g : U ⟶ V, a₁ ≫ g = f₁ ∧ a₂ ≫ g = f₂ := by
  classical
  let val : ∀ d, U.obj d → V.obj d := fun d y =>
    if h : ∃ x, a₁.app d x = y then f₁.app d h.choose
    else f₂.app d ((hcover d y).resolve_left h).choose
  have hval₁ : ∀ d x, val d (a₁.app d x) = f₁.app d x := fun d x => by
    simp only [val]
    rw [dif_pos ⟨x, rfl⟩]
    exact h₁₁ d _ _ (Exists.choose_spec (p := fun x' => a₁.app d x' = a₁.app d x) ⟨x, rfl⟩)
  have hval₂ : ∀ d x, val d (a₂.app d x) = f₂.app d x := fun d x => by
    simp only [val]
    by_cases h : ∃ x', a₁.app d x' = a₂.app d x
    · rw [dif_pos h]
      exact h₁₂ d _ _ h.choose_spec
    · rw [dif_neg h]
      exact h₂₂ d _ _ ((hcover d (a₂.app d x)).resolve_left h).choose_spec
  let g : U ⟶ V :=
    { app := fun d => ↾(val d)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun y => by
        change val d' (U.map θ y) = V.map θ (val d y)
        rcases hcover d y with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · rw [← NatTrans.naturality_apply a₁ θ x, hval₁, hval₁, NatTrans.naturality_apply f₁ θ x]
        · rw [← NatTrans.naturality_apply a₂ θ x, hval₂, hval₂, NatTrans.naturality_apply f₂ θ x] }
  exact ⟨g, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => hval₁ d x,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => hval₂ d x⟩

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {Alg : Set (V _⦋0⦌)} {b : V _⦋0⦌}

/-- A vertex pushes into the algebra vertices when one of its pushforwards does. -/
theorem pushesInto_of_edge (hq : IsCoCartesianFibration q) (hAlg : IsPushforwardClosed q Alg)
    {e : V _⦋1⦌} (he : IsCoCartesianEdge q e) (heq : q.app _ e = (NFin.rho 2 0).edge)
    (hA : V.δ 0 e ∈ Alg) : PushesInto q Alg (V.δ 1 e) := by
  intro e' hs hq' he'
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨σ, h₂, h₁, -⟩ := he.exists_two_simplex e' hs
    ((NFin.{u}).σ 1 (NFin.rho 2 0).edge) ((δ_comp_σ_succ_apply (i := 1) _).trans heq.symm)
    ((δ_comp_σ_self_apply (i := 1) _).trans hq'.symm)
  have hco : IsCoCartesianEdge q (V.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hq.1 σ (h₂.symm ▸ he) (h₁.symm ▸ he')
  have hmem := hAlg _ hco ((congrArg (· ∈ Alg) ?_).mpr hA)
  · refine (congrArg (· ∈ Alg) ?_).mp hmem
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      (congrArg (fun z => V.δ 0 z) h₁)
  · exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      (congrArg (fun z => V.δ 0 z) h₂)

/-- The index of the projection to the algebra colour keeps the first member. -/
theorem standardEnvelope_toAlgebra :
    standardEnvelope.app (op ⦋1⦌) (ComposableArrows.mk₁ StandardFamily.toAlgebra.{u}) =
      (NFin.rho 2 0).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  funext (i : Fin 2)
  refine (SmallFamily.toAlgebra.{u}.hom.hom.2 i).trans ?_
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> rfl

/-- An edge of standard families is inert when it is coCartesian among all families. -/
def IsInertStandard (e : (nerve StandardFamily.{u}) _⦋1⦌) : Prop :=
  IsCoCartesianEdge moduleEnvelope
    ((nerveMap (standardInclusion ⋙ isSmall.ι ⋙ splitInclusion)).app _ e)

/-- A morphism with one preimage at each point is inert. -/
theorem isInertStandard_mk₁ {X Y : StandardFamily.{u}} (f : X ⟶ Y)
    (ι : Fin (SmallFamily.points Y.obj).1 → Fin (SmallFamily.points X.obj).1)
    (hf : ∀ j, (SmallFamily.onPoints f.hom).fibre j = [ι j]) :
    IsInertStandard (ComposableArrows.mk₁ f) := by
  unfold IsInertStandard
  rw [nerveMap_app_mk₁]
  exact ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ ι hf

/-- The morphisms to the empty family are inert. -/
theorem isInertStandard_to_empty {X : StandardFamily.{u}} (f : X ⟶ StandardFamily.empty) :
    IsInertStandard (ComposableArrows.mk₁ f) :=
  isInertStandard_mk₁ f (fun j => Fin.elim0 j) fun j => Fin.elim0 j

/-- The projection of the pair to the module colour is inert. -/
theorem isInertStandard_projection :
    IsInertStandard (ComposableArrows.mk₁ StandardFamily.projection.{u}) :=
  isInertStandard_mk₁ _ (fun _ => (1 : Fin 2)) fun (j : Fin 1) => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- The projection of the pair to the algebra colour is inert. -/
theorem isInertStandard_toAlgebra :
    IsInertStandard (ComposableArrows.mk₁ StandardFamily.toAlgebra.{u}) :=
  isInertStandard_mk₁ _ (fun _ => (0 : Fin 2)) fun (j : Fin 1) => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- The index of the places of an action is that of their families. -/
theorem partInclusion_standardEnvelope :
    partInclusion ≫ standardEnvelope = partIndex.{u} := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  exact congrArg (fun F : ActionNode.Part.{u} ⥤ FinPtd.{u} => (orderNerveMap F).app d s)
    TransportNode.ofAction_toStandard.{u}

/-- The projection of an action is that of the pair. -/
theorem partInclusion_projected :
    partInclusion.app _ (edgeOfLE ActionNode.Part.pair_le_projected.{u}) =
      ComposableArrows.mk₁ StandardFamily.projection :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edge of the cylinder over the pair is the projection to the algebra colour. -/
theorem standardCylinder_pair :
    standardCylinder.app _ ((nerve ActionNode.Part.{u}).σ 0
        (nerveEquiv.symm ActionNode.Part.pair), stdSimplex.objEquiv.symm (𝟙 _)) =
      ComposableArrows.mk₁ StandardFamily.toAlgebra.{u} :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edges of the cylinder over a place are inert. -/
theorem isInertStandard_cylinder (a : (nerve ActionNode.Part.{u}) _⦋0⦌) :
    IsInertStandard (standardCylinder.app _
      ((nerve ActionNode.Part.{u}).σ 0 a, stdSimplex.objEquiv.symm (𝟙 _))) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  by_cases hp : a = ActionNode.Part.pair
  · subst hp
    rw [standardCylinder_pair]
    exact isInertStandard_toAlgebra
  · obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (standardCylinder.app _
      ((nerve ActionNode.Part.{u}).σ 0 (nerveEquiv.symm a), stdSimplex.objEquiv.symm (𝟙 _)))
    rw [hf]
    obtain rfl : Y = StandardFamily.empty := by
      refine (congrArg (fun s : ComposableArrows StandardFamily.{u} 1 => s.obj 1) hf).symm.trans ?_
      obtain ⟨_ | s, h⟩ := a
      · rfl
      · cases s <;>
          first
            | (exact absurd rfl hp)
            | (exact absurd rfl h)
            | rfl
    exact isInertStandard_to_empty f

/-- The pair goes to the algebra colour. -/
theorem TransportNode.pair_le_algebra :
    (WithBot.some TransportSlot.pair : TransportNode.{u}) ≤ WithBot.some .algebra :=
  WithBot.coe_le_coe.2 (Or.inr (Or.inl ⟨rfl, nofun⟩))

/-- A place of the module colour is the place of an action with the same name. -/
theorem TransportNode.ofAction_splitPlace {a : TransportNode.{u}} (ha : a.IsModule) :
    TransportNode.ofAction (CylinderPlace.splitPlace a).1 = a ∧
      (CylinderPlace.splitPlace a).1.1.IsModule := by
  rcases a with _ | s
  · exact ⟨rfl, nofun, nofun⟩
  · cases s <;>
      first
        | exact absurd rfl ha.1
        | exact absurd rfl ha.2.1
        | exact absurd rfl ha.2.2
        | exact ⟨rfl, nofun, nofun⟩

/-- Prescribing sections along a map with a section prescribes them at its end. -/
theorem relativeSections_comp_of_section {A A' W S : SSet.{u}} {p : V ⟶ S} {v : W ⟶ S}
    {P : (W ⟶ V) → Prop} (m : A' ⟶ W) (B : A' ⟶ V) (e : A ⟶ A') (s : A' ⟶ A)
    (he : s ≫ e = 𝟙 A') :
    relativeSections p v P (e ≫ m) (e ≫ B) = relativeSections p v P m B := by
  have key : ∀ {A₁ A₂ : SSet.{u}} (m₁ : A₁ ⟶ W) (B₁ : A₁ ⟶ V) (m₂ : A₂ ⟶ W) (B₂ : A₂ ⟶ V),
      (∀ {T : SSet.{u}} (f : W ⊗ T ⟶ V), m₁ ▷ T ≫ f = fst A₁ T ≫ B₁ →
        m₂ ▷ T ≫ f = fst A₂ T ≫ B₂) →
          relativeSections p v P m₁ B₁ ≤ relativeSections p v P m₂ B₂ := by
    intro A₁ A₂ m₁ B₁ m₂ B₂ h
    let Y := relativeSections p v P m₁ B₁
    have hle := range_curry_le_relativeSections (q := p) (v := v) (P := P) (m := m₂) (B := B₂)
      (uncurry Y.ι) uncurry_relativeSections_comp (h _ whiskerRight_uncurry_relativeSections)
      fun y => (relativeSections_vertex y).1
    rw [curry_uncurry] at hle
    exact (Subfunctor.range_ι Y).ge.trans hle
  refine le_antisymm (key _ _ _ _ fun f hf => ?_) (key _ _ _ _ fun f hf => ?_)
  · calc m ▷ _ ≫ f = (s ≫ e ≫ m) ▷ _ ≫ f := by rw [reassoc_of% he]
      _ = s ▷ _ ≫ (e ≫ m) ▷ _ ≫ f := by rw [comp_whiskerRight_assoc]
      _ = _ := by rw [hf, whiskerRight_fst_assoc, reassoc_of% he]
  · rw [comp_whiskerRight_assoc, hf, whiskerRight_fst_assoc]

variable (hq : IsSymmetricMonoidal q)
include hq

/-- An action on standard families is one of places without the pushforward. -/
theorem isPartAction_of_isStandardAction (hAlg : IsPushforwardClosed q Alg)
    {g : nerve StandardFamily.{u} ⟶ V} (hg : g ≫ q = standardEnvelope)
    (h : IsStandardAction q Alg g) : IsPartAction q Alg (partInclusion ≫ g) := by
  refine ⟨?_, ?_⟩
  · change IsCoCartesianEdge q (g.app _ (partInclusion.app _ _))
    rw [partInclusion_projected]
    exact h.1 _ isInertStandard_projection
  · let e := g.app (op ⦋1⦌) (ComposableArrows.mk₁ StandardFamily.toAlgebra.{u})
    have he : q.app _ e = (NFin.rho 2 0).edge := by
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) _).trans
        standardEnvelope_toAlgebra
    have hA : V.δ 0 e ∈ Alg := by
      refine Set.mem_of_eq_of_mem ?_ (h.2 StandardFamily.algebra fun _ => Set.notMem_empty _)
      exact ((δ_naturality_apply g 0 _).symm.trans
        (congrArg (g.app _) (ComposableArrows.ext₀ rfl)))
    have := pushesInto_of_edge hq.isCoCartesianFibration hAlg (h.1 _ isInertStandard_toAlgebra) he
      hA
    refine (congrArg (PushesInto q Alg) ?_).mp this
    exact (δ_naturality_apply g 1 _).symm.trans (congrArg (g.app _) (ComposableArrows.ext₀ rfl))

/-- **Actions without the pushforward extend to the shape with the algebra colour and the empty
family**, the pair being pushed to the algebra colour. -/
theorem exists_transportExtension {T₀ T : SSet.{u}} (i : T₀ ⟶ T) [Mono i]
    (f₀ : nerve StandardFamily.{u} ⊗ T₀ ⟶ V) (f₁ : (nerve ActionNode.Part.{u}) ⊗ T ⟶ V)
    (h₀ : f₀ ≫ q = fst _ T₀ ≫ standardEnvelope)
    (h₁ : f₁ ≫ q = fst _ T ≫ partInclusion ≫ standardEnvelope)
    (hj : partInclusion ▷ T₀ ≫ f₀ = (nerve ActionNode.Part.{u}) ◁ i ≫ f₁)
    (hA : partModules.ι ▷ T ≫ f₁ = fst _ T ≫ SSet.const b)
    (hP : ∀ t e, IsInertStandard e →
      IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const t) ≫ f₀).app (op ⦋1⦌) e)) :
    ∃ Fa : nerve TransportNode.{u} ⊗ T ⟶ V, Fa ≫ q = fst _ T ≫ transportNerve ≫ standardEnvelope ∧
      nerveMap TransportNode.ofAction.monotone.functor ▷ T ≫ Fa = f₁ ∧
      (∀ d s t, Fa.app d (s, i.app d t) = f₀.app d (transportNerve.app d s, t)) ∧
      (∀ d (s : (nerve TransportNode.{u}).obj d) (t : T.obj d),
        (∀ j, (s.obj j).IsModule) → Fa.app d (s, t) = (SSet.const b : T ⟶ V).app d t) ∧
      ∀ t : T _⦋0⦌, IsCoCartesianEdge q
        (Fa.app (op ⦋1⦌) (edgeOfLE TransportNode.pair_le_algebra, T.σ 0 t)) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  -- the cylinder on the places, with the given values at the first parameters
  let H : (nerve ActionNode.Part.{u} ⊗ T) ⊗ Δ[1] ⟶ NFin.{u} :=
    fst (nerve ActionNode.Part.{u}) T ▷ Δ[1] ≫ standardCylinder ≫ standardEnvelope
  let g₀ : (nerve ActionNode.Part.{u} ⊗ T₀) ⊗ Δ[1] ⟶ V :=
    lift (fst (nerve ActionNode.Part.{u}) T₀ ▷ Δ[1] ≫ standardCylinder) 
      (fst _ _ ≫ snd (nerve ActionNode.Part.{u}) T₀) ≫ f₀
  have hH : ι₀ ≫ H = f₁ ≫ q := by
    simp only [H]
    rw [ι₀_comp_assoc, reassoc_of% ι₀_standardCylinder.{u}, h₁, Category.assoc]
  have hg : g₀ ≫ q = (nerve ActionNode.Part.{u} ◁ i) ▷ Δ[1] ≫ H := by
    simp only [g₀, H]
    rw [Category.assoc, h₀, lift_fst_assoc, Category.assoc, ← comp_whiskerRight_assoc,
      whiskerLeft_fst]
  have hg₀ : ι₀ ≫ g₀ = (nerve ActionNode.Part.{u}) ◁ i ≫ f₁ := by
    rw [← hj]
    simp only [g₀]
    rw [← Category.assoc]
    refine congrArg (· ≫ f₀) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₀_comp_assoc, ι₀_standardCylinder, whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc, whiskerRight_snd]
  have : Mono (nerve ActionNode.Part.{u} ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (CategoryTheory.mono_iff_injective _).2 fun x x' e => Prod.ext
      (congrArg Prod.fst e :) ((CategoryTheory.mono_iff_injective _).1
        ((NatTrans.mono_iff_mono_app i).1 inferInstance d) (congrArg Prod.snd e :))
  obtain ⟨G, hGq, hGi, hG₀, hGc⟩ := hc.exists_coCartesian_homotopy_of_mono
    (nerve ActionNode.Part.{u} ◁ i) f₁ H g₀ hH hg hg₀ fun k => by
      obtain ⟨a, t⟩ := k
      refine (congrArg (IsCoCartesianEdge q) ?_).mp (hP t _ (isInertStandard_cylinder a))
      exact (congrArg (fun z => f₀.app (op ⦋1⦌) (_, z)) (const_app_one t
        (standardCylinder.app (op ⦋1⦌)
        ((nerve ActionNode.Part.{u}).σ 0 a, stdSimplex.objEquiv.symm (𝟙 _))))).trans
        (component_eq_app_σ g₀ (a, t)).symm
  let Fa : nerve TransportNode.{u} ⊗ T ⟶ V :=
    lift (lift (fst _ _ ≫ toCylinder ≫ fst _ _) (snd _ _)) (fst _ _ ≫ toCylinder ≫ snd _ _) ≫ G
  have hFaq : Fa ≫ q = fst _ T ≫ transportNerve ≫ standardEnvelope := by
    simp only [Fa]
    rw [Category.assoc, hGq]
    simp only [H]
    rw [← reassoc_of% toCylinder_standardCylinder.{u}]
    simp only [← Category.assoc]
    congr 2
  have hFapart : nerveMap TransportNode.ofAction.monotone.functor ▷ T ≫ Fa = f₁ := by
    rw [← hG₀]
    simp only [Fa]
    rw [← Category.assoc]
    refine congrArg (· ≫ G) ?_
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ => ?_
    exact congrArg (fun z : (nerve ActionNode.Part.{u} ⊗ Δ[1] : SSet.{u}).obj d =>
      (((z.1, t), z.2) :
        ((nerve ActionNode.Part.{u} ⊗ T) ⊗ Δ[1] : SSet.{u}).obj d))
      (ConcreteCategory.congr_hom (NatTrans.congr_app ofAction_toCylinder.{u} d) s)
  have hFai : nerve TransportNode.{u} ◁ i ≫ Fa = transportNerve ▷ T₀ ≫ f₀ := by
    let c₀ : nerve TransportNode.{u} ⊗ T₀ ⟶ (nerve ActionNode.Part.{u} ⊗ T₀) ⊗ Δ[1] :=
      lift (lift (fst _ _ ≫ toCylinder ≫ fst _ _) (snd _ _)) (fst _ _ ≫ toCylinder ≫ snd _ _)
    calc nerve TransportNode.{u} ◁ i ≫ Fa = c₀ ≫ (nerve ActionNode.Part.{u} ◁ i) ▷ Δ[1] ≫ G := by
          simp only [c₀, Fa]
          refine (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ G) ?_).trans (Category.assoc _ _ _))
          refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
            ?_ <;> simp only [Category.assoc, lift_fst, lift_snd, whiskerLeft_fst, whiskerLeft_snd,
              whiskerRight_fst, whiskerRight_snd, lift_fst_assoc, lift_snd_assoc,
              whiskerLeft_fst_assoc]
      _ = c₀ ≫ g₀ := by rw [hGi]
      _ = transportNerve ▷ T₀ ≫ f₀ := by
          simp only [c₀, g₀]
          rw [← Category.assoc]
          refine congrArg (· ≫ f₀) ?_
          rw [← toCylinder_standardCylinder.{u}]
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · simp only [Category.assoc, lift_fst, whiskerRight_fst]
            refine (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ standardCylinder) ?_).trans (Category.assoc _ _ _))
            refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
          · simp
  have hFac : ∀ t : T _⦋0⦌, IsCoCartesianEdge q
      (Fa.app (op ⦋1⦌) (edgeOfLE TransportNode.pair_le_algebra, T.σ 0 t)) := fun t => by
    refine (congrArg (IsCoCartesianEdge q) ?_).mp (hGc (nerveEquiv.symm ActionNode.Part.pair, t))
    refine (component_eq_app_σ G _).trans ?_
    refine congrArg (G.app _) (Prod.ext (Prod.ext ?_ rfl) ?_)
    · exact orderChain_ext fun j => by fin_cases j <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl
  clear_value Fa
  have hFa₀ : ∀ d (s : (nerve TransportNode.{u}).obj d) (t : T₀.obj d),
      Fa.app d (s, i.app d t) = f₀.app d (transportNerve.app d s, t) := fun d s t =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hFai d)
      ((s, t) : (nerve TransportNode.{u} ⊗ T₀ : SSet.{u}).obj d)
  have hFamod : ∀ d (s : (nerve TransportNode.{u}).obj d) (t : T.obj d),
      (∀ j, (s.obj j).IsModule) → Fa.app d (s, t) = (SSet.const b : T ⟶ V).app d t := by
    intro d s t hs
    let s' : (nerve ActionNode.Part.{u}).obj d := (toCylinder.app d s).1
    have hs' : (nerveMap TransportNode.ofAction.monotone.functor).app d s' = s :=
      orderChain_ext fun j => (TransportNode.ofAction_splitPlace (hs j)).1
    have hm : s' ∈ partModules.obj d := fun φ =>
      (TransportNode.ofAction_splitPlace (hs _)).2
    rw [← hs']
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hFapart d)
      ((s', t) : (nerve ActionNode.Part.{u} ⊗ T : SSet.{u}).obj d)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hA d)
      ((⟨s', hm⟩, t) : ((partModules.{u} : SSet.{u}) ⊗ T : SSet.{u}).obj d)).trans
      (congrArg (fun φ => φ.app d
          ((⟨s', hm⟩, t) : ((partModules.{u} : SSet.{u}) ⊗ T : SSet.{u}).obj d))
        (SSet.comp_const (fst (partModules.{u} : SSet.{u}) T) b))
  exact ⟨Fa, hFaq, hFapart, hFa₀, hFamod, hFac⟩

/-- **Families on the shape with the algebra colour and the empty family extend to all chains of
standard families**, any values at part of the parameters being kept. -/
theorem exists_extension_of_transportNerve {T₀ T : SSet.{u}} (i : T₀ ⟶ T) [Mono i]
    (f₀ : nerve StandardFamily.{u} ⊗ T₀ ⟶ V) (Fa : nerve TransportNode.{u} ⊗ T ⟶ V)
    (h₀ : f₀ ≫ q = fst _ T₀ ≫ standardEnvelope)
    (hFaq : Fa ≫ q = fst _ T ≫ transportNerve ≫ standardEnvelope)
    (hFa₀ : ∀ d s t, Fa.app d (s, i.app d t) = f₀.app d (transportNerve.app d s, t))
    (hFamod : ∀ d (s : (nerve TransportNode.{u}).obj d) (t : T.obj d),
      (∀ j, (s.obj j).IsModule) → Fa.app d (s, t) = (SSet.const b : T ⟶ V).app d t) :
    ∃ g : nerve StandardFamily.{u} ⊗ T ⟶ V, g ≫ q = fst _ T ≫ standardEnvelope ∧
      nerve StandardFamily.{u} ◁ i ≫ g = f₀ ∧ transportNerve ▷ T ≫ g = Fa := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  let W := nerve StandardFamily.{u}
  -- the free chains of the shape
  let S' : T.Subcomplex := Subcomplex.range i
  let U₁ : (W ⊗ T).Subcomplex := (Subcomplex.range transportNerve.{u}).unionProd S'
  let a₁ : W ⊗ T₀ ⟶ (U₁ : SSet.{u}) := Subcomplex.lift (W ◁ i) (by
    rintro d _ ⟨⟨w, t⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨t, rfl⟩))
  let a₂ : nerve TransportNode.{u} ⊗ T ⟶ (U₁ : SSet.{u}) :=
    Subcomplex.lift (transportNerve ▷ T) (by
      rintro d _ ⟨⟨s, t⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨s, rfl⟩))
  obtain ⟨F₁, hF₁₀, hF₁a⟩ := exists_desc_of_cover a₁ a₂ f₀ Fa (fun d y => by
      obtain ⟨⟨w, t⟩, hy⟩ := y
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with ⟨t', ht⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨(w, t'), Subtype.ext (Prod.ext rfl ht)⟩
      · exact Or.inr ⟨(s, t), Subtype.ext (Prod.ext hs rfl)⟩)
    (fun d x x' e => by
      have hx := congrArg (fun z => z.1) e
      obtain ⟨w, t⟩ := x
      obtain ⟨w', t'⟩ := x'
      obtain rfl : w = w' := congrArg Prod.fst hx
      obtain rfl : t = t' := (CategoryTheory.mono_iff_injective _).1
        ((NatTrans.mono_iff_mono_app i).1 inferInstance d) (congrArg Prod.snd hx)
      rfl)
    (fun d x x' e => by
      have hx := congrArg (fun z => z.1) e
      obtain ⟨w, t⟩ := x
      obtain ⟨s, t'⟩ := x'
      obtain rfl : w = transportNerve.app d s := congrArg Prod.fst hx
      obtain rfl : i.app d t = t' := congrArg Prod.snd hx
      exact (hFa₀ d s t).symm)
    (fun d x x' e => by
      have hx := congrArg (fun z => z.1) e
      obtain ⟨s, t⟩ := x
      obtain ⟨s', t'⟩ := x'
      obtain rfl : t = t' := congrArg Prod.snd hx
      obtain ⟨⟨n⟩⟩ := d
      rcases eq_or_isModule_of_transportNerve_eq (congrArg Prod.fst hx :) with rfl | ⟨hs, hs'⟩
      · rfl
      · exact (hFamod _ s t hs).trans (hFamod _ s' t hs').symm)
  have hF₁q : F₁ ≫ q = U₁.ι ≫ fst W T ≫ standardEnvelope := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨w, t⟩, hy⟩ => ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with ⟨t', rfl⟩ | ⟨s, rfl⟩
    · exact (congrArg (fun φ => q.app d (φ.app d (w, t'))) hF₁₀).trans
        (congrArg (fun φ => φ.app d (w, t')) h₀)
    · exact (congrArg (fun φ => q.app d (φ.app d (s, t))) hF₁a).trans
        (congrArg (fun φ => φ.app d (s, t)) hFaq)
  -- the free chains
  let Z : StandardFamily.{u} → Prop := fun X => StandardFamily.IsWithoutAlgebra X
  let U₂ : (W ⊗ T).Subcomplex := (free Z).unionProd S'
  have hle : U₁ ≤ U₂ := fun d y hy => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (range_transportNerve_le_free d h))
  let A : (U₂ : SSet.{u}).Subcomplex := U₁.preimage U₂.ι
  have hvert : ∀ v : (U₂ : SSet.{u}) _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
    obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective v.1.1
    have key : ∀ a : TransportNode.{u}, TransportNode.family a = X →
        (v.1.1 ∈ (Subcomplex.range transportNerve.{u}).obj (op ⦋0⦌)) := fun a ha =>
      ⟨nerveEquiv.symm a, (ComposableArrows.ext₀ ha).trans hX⟩
    rcases StandardFamily.eq_cases X with rfl | rfl | rfl | rfl
    · exact key (some .empty) rfl
    · exact key (some .algebra) rfl
    · exact key none rfl
    · exact key (some .pair) rfl
  obtain ⟨F₂, hF₂A, hF₂q⟩ := IsFinalOver.exists_extension A hvert
    (Subcomplex.fromPreimage U₁ U₂.ι ≫ F₁) (U₂.ι ≫ fst W T ≫ standardEnvelope) (by
      rw [Category.assoc, hF₁q, Subcomplex.fromPreimage_ι_assoc]) (fun n y _ hy => by
    refine hq.isFinalOver_of_app_eq_zero ?_
    obtain ⟨⟨w, t⟩, hy₂⟩ := y
    have hw : w ∈ (free Z).obj (op ⦋n + 1⦌) :=
      ((Subcomplex.mem_unionProd_iff _ _ _).1 hy₂).resolve_left fun h =>
        hy ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
    have hlast : (w : ComposableArrows StandardFamily.{u} (n + 1)).obj (Fin.last (n + 1)) =
        StandardFamily.empty := by
      by_contra hne
      exact hy ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr (mem_range_transportNerve hw hne)))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF₁q _) _).trans ?_
    exact (congrArg (fun z => standardEnvelope.app (op ⦋0⦌) z) (ComposableArrows.ext₀ hlast)).trans
      (ComposableArrows.ext₀ rfl : standardEnvelope.app (op ⦋0⦌)
        (nerveEquiv.symm StandardFamily.empty) = NFin.pt 0))
  -- all chains
  have hfree : innerAnodyneExtensions (free Z).ι := by
    refine innerAnodyneExtensions_free_of_guards (fun {a b} _ hb _ => ?_) (fun {a} ha => ?_)
      fun {a b c} f g ha hb hc hf hg => ?_
    · obtain ⟨z, f, hz, hf, hlift⟩ := StandardFamily.exists_guard b hb
      exact ⟨z, f, hz, hf, fun {a} ha g => hlift ha g⟩
    · rw [StandardFamily.isNull_iff ha ha]
      exact fun h => h (StandardFamily.keepsAlgebra_id _)
    · rw [StandardFamily.isNull_iff ha hb, not_not] at hf
      rw [StandardFamily.isNull_iff hb hc, not_not] at hg
      rw [StandardFamily.isNull_iff ha hc, not_not]
      exact hf.comp hg
  have := innerAnodyneExtensions_unionProd_ι' (free Z) S' hfree q hc.1.mem
  have sq : CommSq F₂ U₂.ι q (fst W T ≫ standardEnvelope) := ⟨hF₂q⟩
  let g : W ⊗ T ⟶ V := sq.lift
  have hgq : g ≫ q = fst W T ≫ standardEnvelope := sq.fac_right
  have hg₁ : ∀ d (y : (U₁ : SSet.{u}).obj d), g.app d y.1 = F₁.app d y := fun d y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) ⟨y.1, hle d y.2⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF₂A d) ⟨⟨y.1, hle d y.2⟩, y.2⟩)
  have hga : ∀ d (s : (nerve TransportNode.{u}).obj d) (t : T.obj d),
      g.app d (transportNerve.app d s, t) = Fa.app d (s, t) := fun d s t =>
    (hg₁ d (a₂.app d (s, t))).trans (congrArg (fun φ => φ.app d (s, t)) hF₁a)
  refine ⟨g, hgq, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨w, t⟩ => ?_
    exact (hg₁ d (a₁.app d (w, t))).trans
      (congrArg (fun φ => φ.app d (w, t)) hF₁₀)
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ => hga d s t

/-- **Actions without the pushforward extend to actions on standard families.** -/
theorem hasExtensions_standard (h0 : ∀ x, q.app _ x = NFin.pt 0 → x ∈ Alg) :
    HasExtensions q standardEnvelope partInclusion (IsStandardAction q Alg) (IsPartAction q Alg)
      (partModules.ι ≫ partInclusion) partModules.ι (𝟙 _) (SSet.const b) := by
  intro T₀ T i _ f₀ f₁ h₀ h₁ hj _ hA hP hP₁
  rw [Category.id_comp] at hA
  have hc := hq.isCoCartesianFibration
  have := hc.1
  obtain ⟨Fa, hFaq, hFapart, hFa₀, hFamod, hFac⟩ :=
    exists_transportExtension hq i f₀ f₁ h₀ h₁ hj hA fun t e he => (hP t).1 e he
  obtain ⟨g, hgq, hgi, hga⟩ := exists_extension_of_transportNerve hq i f₀ Fa h₀ hFaq hFa₀ hFamod
  have hgpart : partInclusion ▷ T ≫ g = f₁ := by
    rw [comp_whiskerRight_assoc, hga, hFapart]
  let W := nerve StandardFamily.{u}
  refine ⟨g, hgq, hgpart, hgi, by rw [comp_whiskerRight_assoc, hgpart, hA], fun t => ?_⟩
  let gt : W ⟶ V := lift (𝟙 W) (SSet.const t) ≫ g
  have hgtq : gt ≫ q = standardEnvelope := by
    simp only [gt]
    rw [Category.assoc, hgq, lift_fst_assoc, Category.id_comp]
  have hempty : ∀ {X : StandardFamily.{u}} (f : X ⟶ StandardFamily.empty),
      IsCoCartesianEdge q (gt.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := fun {X} f => by
    refine hq.isCoCartesianEdge_of_target_zero ?_
    refine (congrArg (q.app _) (δ_naturality_apply gt 0 _).symm).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hgtq _) _).trans ?_
    exact ComposableArrows.ext₀ rfl
  have hedge : IsCoCartesianEdge q
      (gt.app (op ⦋1⦌) (ComposableArrows.mk₁ StandardFamily.toAlgebra)) := by
    refine (congrArg (IsCoCartesianEdge q) ?_).mp (hFac t)
    let s : (nerve TransportNode.{u}) _⦋1⦌ := edgeOfLE TransportNode.pair_le_algebra
    have hs : transportNerve.app (op ⦋1⦌) s = ComposableArrows.mk₁ StandardFamily.toAlgebra :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (congrArg (fun φ => φ.app (op ⦋1⦌) (s, T.σ 0 t)) hga).symm.trans ?_
    exact (congrArg (fun z => g.app (op ⦋1⦌) (z, T.σ 0 t)) hs).trans
      (congrArg (fun z => g.app (op ⦋1⦌) (ComposableArrows.mk₁ StandardFamily.toAlgebra.{u}, z))
        (const_app_one t
          (show W _⦋1⦌ from ComposableArrows.mk₁ StandardFamily.toAlgebra.{u})).symm)
  refine isStandardAction_of_projections gt (fun X => ?_) ?_ hedge hempty ?_ ?_
  · have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
    refine (congrArg (IsCoCartesianEdge q) ?_).mp
      (isCoCartesianEdge_σ hc.1 (gt.app (op ⦋0⦌) (nerveEquiv.symm X)))
    exact (σ_naturality_apply gt 0 _).symm.trans
      (congrArg (gt.app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq X))
  · have := (hP₁ t).1
    rw [← hgpart] at this
    refine (congrArg (IsCoCartesianEdge q) ?_).mp this
    exact congrArg (fun e => gt.app (op ⦋1⦌) e) partInclusion_projected
  · have hpush := (hP₁ t).2
    rw [← hgpart] at hpush
    have hδ : W.δ 0 (ComposableArrows.mk₁ StandardFamily.toAlgebra.{u}) =
        nerveEquiv.symm StandardFamily.algebra := ComposableArrows.ext₀ rfl
    refine Set.mem_of_eq_of_mem ((congrArg (gt.app (op ⦋0⦌)) hδ.symm).trans
      (δ_naturality_apply gt 0 _)) (hpush _ ?_ ?_ hedge)
    · refine (δ_naturality_apply gt 1 _).symm.trans ?_
      exact congrArg (gt.app _) (ComposableArrows.ext₀ rfl)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hgtq _) _).trans
        standardEnvelope_toAlgebra
  · exact h0 _ ((ConcreteCategory.congr_hom (NatTrans.congr_app hgtq _) _).trans
      (ComposableArrows.ext₀ rfl))

omit hq in
/-- An action on standard families is prescribed on all places of the module colour at once. -/
theorem relativeSections_partModules_eq_standardActions :
    relativeSections q standardEnvelope (IsStandardAction q Alg)
      (partModules.{u}.ι ≫ partInclusion) (SSet.const b) = standardActions q Alg b := by
  let s : (partModules.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨nerveEquiv.symm ActionNode.Part.colour, fun _ => ⟨nofun, nofun⟩⟩
  let m : (Δ[0] : SSet.{u}) ⟶ nerve StandardFamily.{u} :=
    SSet.const (nerveEquiv.symm StandardFamily.module)
  let e : (partModules.{u} : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hm : partModules.{u}.ι ≫ partInclusion = e ≫ m := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    have hobj : ∀ j, ((partModules.{u}.ι ≫ partInclusion).app d ⟨x, hx⟩).obj j =
        StandardFamily.module := fun j => by
      refine (TransportNode.isModule_iff _).1 ?_
      obtain ⟨h₁, h₂⟩ := hx (SimplexCategory.const ⦋0⦌ _ j)
      revert h₁ h₂
      change (x.obj j).1 ≠ _ → (x.obj j).1 ≠ _ → (TransportNode.ofSlot (x.obj j).1).IsModule
      generalize (x.obj j).1 = a
      intro h₁ h₂
      rcases a with _ | c
      · exact TransportNode.isModule_none
      · cases c <;>
          first
            | exact absurd rfl h₁
            | exact absurd rfl h₂
            | exact TransportNode.isModule_projected
            | exact TransportNode.isModule_acted
    exact CategoryTheory.Functor.ext hobj fun j k f => StandardFamily.hom_ext_of_isWithoutAlgebra
      ((congrArg StandardFamily.IsWithoutAlgebra (hobj j)).mpr
        StandardFamily.isWithoutAlgebra_module) _ _
  rw [hm, show (SSet.const b : (partModules.{u} : SSet.{u}) ⟶ V) = e ≫ SSet.const b from
    (SSet.comp_const _ _).symm]
  exact relativeSections_comp_of_section _ _ _ (SSet.const s)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **Restriction to the places without the pushforward is a trivial fibration** of actions. -/
theorem exists_trivialFibration_standardActions (hAlg : IsPushforwardClosed q Alg)
    (h0 : ∀ x, q.app _ x = NFin.pt 0 → x ∈ Alg) :
    ∃ r : (standardActions q Alg b : SSet.{u}) ⟶ (partActions q Alg b : SSet.{u}),
      r ≫ (partActions q Alg b).ι =
          (standardActions q Alg b).ι ≫ (MonoidalClosed.pre partInclusion.{u}).app V ∧
        SSet.trivialFibrations r := by
  have h := (hasExtensions_standard (b := b) hq h0).exists_trivialFibration
    (Category.id_comp _).symm fun f hf _ hPf => isPartAction_of_isStandardAction hq hAlg hf hPf
  rw [Category.id_comp, partInclusion_standardEnvelope,
    relativeSections_partModules_eq_standardActions] at h
  exact h

/-- **A final action without the pushforward gives a final action on standard families.** -/
theorem exists_isStronglyFinal_standardActions (hAlg : IsPushforwardClosed q Alg)
    (h0 : ∀ x, q.app _ x = NFin.pt 0 → x ∈ Alg)
    (h : ∃ z : (partActions q Alg b : SSet.{u}) _⦋0⦌, IsStronglyFinal z) :
    ∃ z : (standardActions q Alg b : SSet.{u}) _⦋0⦌, IsStronglyFinal z := by
  rw [← relativeSections_partModules_eq_standardActions]
  refine ((hasExtensions_standard hq h0).exists_isStronglyFinal_iff (Category.id_comp _).symm
    fun f hf _ hPf => isPartAction_of_isStandardAction hq hAlg hf hPf).2 ?_
  rw [Category.id_comp, partInclusion_standardEnvelope]
  exact h

end FieldTheoryResults.DefectTriple

end
