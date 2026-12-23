/-
Centralizers in a symmetric monoidal ∞-category and actions of an algebra on itself.
-/
import Canon.Lemmas.ChainFactorization.Centralizers
import Canon.Lemmas.InfinityCat.CoCartesianLiftImage
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionSections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StandardExtension

/-!
# Centralizers of identities as final actions

Let `q` be a symmetric monoidal ∞-category and `A` a part of it, which acts on the whole.  An
extension of the identity of an object `b` is an object `Z` of `A` with a unit and a map
`Z ⊗ b ⟶ b` under `b`; this is an action on `b` without the pushforward.  So the centralizer of the
identity of `b` is the final action (Lurie, *Higher algebra*, 5.3.1).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isHomTerminal_iff_of_lift`: comparison of final sections.
* `ChainFactorization.toPart_diagram`: the diagram of an extension is that of an action.
* `ChainFactorization.exists_isCentralizer_iff_partActions`: centralizers of identities and final
  actions.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Sections in a simplicial set that is determined by a map `t` and by the base are final when
their images under `t` are. -/
theorem exists_isHomTerminal_iff_of_lift {A₁ A₂ W₁ W₂ V₁ V₂ R S : SSet.{u}} {r : V₁ ⟶ R}
    {q : V₂ ⟶ S} {v₁ : W₁ ⟶ R} {v₂ : W₂ ⟶ S} {P₁ : (W₁ ⟶ V₁) → Prop} {P₂ : (W₂ ⟶ V₂) → Prop}
    {m₁ : A₁ ⟶ W₁} {m₂ : A₂ ⟶ W₂} {B₁ : A₁ ⟶ V₁} {B₂ : A₂ ⟶ V₂} (k : W₁ ≅ W₂) (t : V₁ ⟶ V₂)
    (π : R ⟶ S) (ht : ∀ {T : SSet.{u}} (f g : T ⟶ V₁), f ≫ t = g ≫ t → f ≫ r = g ≫ r → f = g)
    (hπ : t ≫ q = r ≫ π) (hv : v₁ ≫ π = k.hom ≫ v₂)
    (a₁ : A₁ ⟶ A₂) (ha₁ : a₁ ≫ m₂ = m₁ ≫ k.hom) (hB₁ : a₁ ≫ B₂ = B₁ ≫ t)
    (hBr : B₁ ≫ r = m₁ ≫ v₁)
    (a₂ : A₂ ⟶ A₁) (ha₂ : a₂ ≫ m₁ = m₂ ≫ k.inv) (hB₂ : a₂ ≫ B₁ ≫ t = B₂)
    (hP : ∀ g : W₁ ⟶ V₁, g ≫ r = v₁ → (P₁ g ↔ P₂ (k.inv ≫ g ≫ t)))
    (hlift : ∀ {T : SSet.{u}} (f : W₂ ⊗ T ⟶ V₂), f ≫ q = fst _ _ ≫ v₂ →
      (∀ y, P₂ (lift (𝟙 _) (SSet.const y) ≫ f)) →
        ∃ g : W₁ ⊗ T ⟶ V₁, g ≫ t = k.hom ▷ T ≫ f ∧ g ≫ r = fst _ _ ≫ v₁)
    (y : (relativeSections q v₂ P₂ m₂ B₂ : SSet.{u}) _⦋0⦌) :
    ∃ z : (relativeSections r v₁ P₁ m₁ B₁ : SSet.{u}) _⦋0⦌,
      (homVertexEquiv _ V₁).symm z.1 ≫ t = k.hom ≫ (homVertexEquiv _ V₂).symm y.1 ∧
        (IsHomTerminal _ z ↔ IsHomTerminal _ y) := by
  revert y
  set S₁ := relativeSections r v₁ P₁ m₁ B₁
  set S₂ := relativeSections q v₂ P₂ m₂ B₂
  intro y
  obtain ⟨g, hgt, hgr⟩ := hlift (uncurry S₂.ι) uncurry_relativeSections_comp
    fun y => (relativeSections_vertex y).1
  have hφ : Subcomplex.range (curry (k.inv ▷ _ ≫ uncurry S₁.ι ≫ t)) ≤ S₂ := by
    refine range_curry_le_relativeSections _ ?_ ?_ fun y => ?_
    · rw [Category.assoc, Category.assoc, hπ, reassoc_of% (uncurry_relativeSections_comp
        (q := r) (v := v₁) (P := P₁) (m := m₁) (B := B₁)), whiskerRight_fst_assoc, hv,
        k.inv_hom_id_assoc]
    · rw [← comp_whiskerRight_assoc, ← ha₂, comp_whiskerRight_assoc,
        reassoc_of% (whiskerRight_uncurry_relativeSections
        (q := r) (v := v₁) (P := P₁) (m := m₁) (B := B₁)), whiskerRight_fst_assoc, hB₂]
    · have h := relativeSections_vertex y
      have e : lift (𝟙 W₂) (SSet.const y) ≫ k.inv ▷ _ ≫ uncurry S₁.ι ≫ t =
          k.inv ≫ (lift (𝟙 W₁) (SSet.const y) ≫ uncurry S₁.ι) ≫ t := by
        rw [lift_whiskerRight_assoc, Category.id_comp, Category.assoc, comp_lift_assoc,
          Category.comp_id, comp_const]
      rw [e]
      exact (hP _ h.2).1 h.1
  have hψ : Subcomplex.range (curry g) ≤ S₁ := by
    refine range_curry_le_relativeSections _ hgr (ht _ _ ?_ ?_) fun y => ?_
    · rw [Category.assoc, hgt, ← comp_whiskerRight_assoc, ← ha₁, comp_whiskerRight_assoc,
        whiskerRight_uncurry_relativeSections, whiskerRight_fst_assoc, hB₁, Category.assoc]
    · rw [Category.assoc, hgr, whiskerRight_fst_assoc, Category.assoc, hBr]
    · refine (hP _ (by rw [Category.assoc, hgr, lift_fst_assoc, Category.id_comp])).2 ?_
      have h := relativeSections_vertex y
      have e : k.inv ≫ (lift (𝟙 W₁) (SSet.const y) ≫ g) ≫ t =
          lift (𝟙 W₂) (SSet.const y) ≫ uncurry S₂.ι := by
        rw [Category.assoc, hgt, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc,
          k.inv_hom_id, comp_const]
      rw [e]
      exact h.1
  let φ : (S₁ : SSet.{u}) ⟶ (S₂ : SSet.{u}) := Subcomplex.lift _ hφ
  let ψ : (S₂ : SSet.{u}) ⟶ (S₁ : SSet.{u}) := Subcomplex.lift _ hψ
  have hφι : W₂ ◁ φ ≫ uncurry S₂.ι = k.inv ▷ _ ≫ uncurry S₁.ι ≫ t := by
    rw [← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]
  have hψι : W₁ ◁ ψ ≫ uncurry S₁.ι = g := by
    rw [← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    rw [← cancel_mono S₁.ι]
    refine uncurry_injective ?_
    rw [Category.id_comp, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc, hψι]
    refine ht _ _ ?_ ?_
    · rw [Category.assoc, hgt, whisker_exchange_assoc, hφι, ← comp_whiskerRight_assoc,
        k.hom_inv_id, id_whiskerRight, Category.id_comp]
    · rw [Category.assoc, hgr, whiskerLeft_fst_assoc, uncurry_relativeSections_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    rw [← cancel_mono S₂.ι]
    refine uncurry_injective ?_
    rw [Category.id_comp, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc, hφι,
      whisker_exchange_assoc, reassoc_of% hψι, hgt, ← comp_whiskerRight_assoc, k.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  refine ⟨ψ.app _ y, ?_, isHomTerminal_iff_of_iso ⟨ψ, φ, hψφ, hφψ⟩ y⟩
  have e₁ := homVertexEquiv_symm_app_eq_lift_comp_uncurry S₁.ι (ψ.app _ y)
  have e₂ := homVertexEquiv_symm_app_eq_lift_comp_uncurry S₂.ι y
  refine (congrArg (· ≫ t) e₁).trans (Eq.trans ?_ (congrArg (k.hom ≫ ·) e₂.symm))
  rw [← const_comp, ← lift_whiskerLeft_assoc, hψι, Category.assoc, hgt, lift_whiskerRight_assoc,
    Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]

end FieldTheoryResults.DefectTriple

namespace ChainFactorization

open FieldTheoryResults.DefectTriple

namespace ExtensionPlace

/-- The places of the diagram as places of an action. -/
def node (s : ExtensionPlace.{u}) : ActionNode.{u} :=
  match s with
  | start => none
  | pair => some .pair
  | projected => some .projected
  | acted => some .acted

/-- The places of an action as places of the diagram. -/
def ofNode (a : ActionNode.{u}) : ExtensionPlace.{u} :=
  match a with
  | none => start
  | some .pair => pair
  | some .projected => projected
  | some .pushed => acted
  | some .acted => acted

/-- A place other than the pair is one of the module colour. -/
theorem isModule_node {s : ExtensionPlace.{u}} (hs : s ≠ pair) : (node s).IsModule := by
  cases s
  case pair => exact absurd rfl hs
  all_goals exact ⟨nofun, nofun⟩

/-- A place of the module colour is not the pair. -/
theorem ofNode_ne_pair {a : ActionNode.{u}} (ha : a.IsModule) : ofNode a ≠ pair := by
  rcases a with _ | s
  · exact nofun
  · cases s
    case pair => exact absurd rfl ha.1
    all_goals exact nofun

/-- At a place other than the pair the word is the module colour. -/
theorem word_of_ne_pair {s : ExtensionPlace.{u}} (hs : s ≠ pair) :
    word s = ModuleFamily.module.{u} := by
  cases s
  case pair => exact absurd rfl hs
  all_goals rfl

/-- At a place other than the pair all points are of the module colour. -/
theorem mem_points_of_ne_pair {s : ExtensionPlace.{u}} (hs : s ≠ pair) (i) :
    i ∈ (word s).points.2 := by
  cases s
  case pair => exact absurd rfl hs
  all_goals exact Set.mem_univ (α := Fin 1) _

/-- Between places other than the pair the morphisms are identities. -/
theorem hom_of_ne_pair {s t : ExtensionPlace.{u}} (hs : s ≠ pair) (ht : t ≠ pair) (h : s ≤ t) :
    hom s t h = eqToHom (word_of_ne_pair hs) ≫ 𝟙 ModuleFamily.module.{u} ≫
      eqToHom (word_of_ne_pair ht).symm := by
  cases s <;> cases t
  all_goals
    first
      | exact absurd rfl hs
      | exact absurd rfl ht
      | exact absurd h (by decide)
      | exact ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- The places of the diagram `𝔪 ⟶ 𝔞𝔪 ⇉ 𝔪` are those of an action other than the pushforward. -/
def toPart : ExtensionPlace.{u} ≃o ActionNode.Part.{u} where
  toFun s := ⟨node s, by cases s <;> exact nofun⟩
  invFun a := ofNode a.1
  left_inv s := by cases s <;> rfl
  right_inv := by
    rintro ⟨_ | s, hs⟩
    · rfl
    · cases s
      case pushed => exact absurd rfl hs
      all_goals rfl
  map_rel_iff' {s t} := (by decide : ∀ s t : ExtensionPlace.{u}, node s ≤ node t ↔ s ≤ t) s t

/-- The words of colours at the places are those of the places of an action. -/
theorem toPart_toFamily :
    toPart.{u}.monotone.functor ⋙ TransportNode.ofAction.monotone.functor ⋙
      TransportNode.toStandard ⋙ standardInclusion ⋙ isSmall.ι ⋙ splitInclusion =
        toFamily.{u} := by
  refine CategoryTheory.Functor.ext (fun s => by cases s <;> rfl) fun s t f => ?_
  have h := leOfHom f
  cases s <;> cases t
  all_goals
    first
      | exact absurd h (by decide)
      | exact ModuleFamily.hom_ext rfl rfl rfl
      | exact ModuleFamily.hom_ext (funext fun (i : Fin 1) => by fin_cases i; rfl)
          (funext fun (i : Fin 2) => by fin_cases i <;> rfl)
          (funext fun (i : Fin 1) => by fin_cases i; rfl)
      | exact ModuleFamily.hom_ext (funext fun (i : Fin 2) => by fin_cases i <;> rfl)
          (funext fun (i : Fin 1) => by fin_cases i; rfl)
          (funext fun (i : Fin 2) => by fin_cases i <;> rfl)

end ExtensionPlace

/-- The diagram of an extension is that of an action without the pushforward. -/
theorem toPart_diagram : nerveMap ExtensionPlace.toPart.{u}.monotone.functor ≫ partInclusion ≫
    nerveMap standardInclusion ≫ smallToPointed ≫ pointedModules.ι = extensionDiagram.{u} := by
  rw [← cancel_mono moduleOperad.ι]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  exact congrArg (fun F : ExtensionPlace.{u} ⥤ ModuleFamily.{u} => s ⋙ F)
    ExtensionPlace.toPart_toFamily

section Extensions

variable {W : SSet.{u}} {q : W ⟶ NFin.{u}} {A : Set (W _⦋0⦌)}

/-- The map to the symmetric monoidal ∞-category. -/
abbrev tensoredOver.toFamily (q : W ⟶ NFin.{u}) (A : Set (W _⦋0⦌)) :
    (tensoredOver q A : SSet.{u}) ⟶ W :=
  (tensoredOver q A).ι ≫ pullback.fst _ _

/-- The places of the diagram of an extension lie over those of an action. -/
theorem extensionDiagram_proj :
    extensionDiagram.{u} ≫ moduleOperad.proj =
      nerveMap ExtensionPlace.toPart.{u}.monotone.functor ≫ partIndex := by
  rw [← toPart_diagram, ← partInclusion_standardEnvelope]
  rfl

/-- A map into the family is determined by its two components. -/
theorem tensoredOver.hom_ext {T : SSet.{u}} {f g : T ⟶ (tensoredOver q A : SSet.{u})}
    (h₁ : f ≫ tensoredOver.toFamily q A = g ≫ tensoredOver.toFamily q A)
    (h₂ : f ≫ tensoredOver.proj q A = g ≫ tensoredOver.proj q A) : f = g := by
  rw [← cancel_mono (tensoredOver q A).ι]
  exact pullback.hom_ext (by simpa using h₁) (by simpa using h₂)

/-- An object over words of modules alone belongs to the family. -/
theorem mem_tensoredOver_of_forall {x : (pullback q moduleOperad.proj : SSet.{u}) _⦋0⦌}
    (h : ∀ i, i ∈ (nerveEquiv ((pullback.snd q moduleOperad.proj).app _ x).1 :
      ModuleFamily.{u}).points.2) : x ∈ (tensoredOver q A).obj (op ⦋0⦌) :=
  (vertex_mem_fullSubcomplex_iff _).2 fun i hi => absurd (h i) hi

/-- An edge that ends over a word of modules alone is coCartesian in the family exactly when its
image is coCartesian. -/
theorem isCoCartesianEdge_proj_iff (hq : IsCoCartesianFibration q)
    {e : (tensoredOver q A : SSet.{u}) _⦋1⦌}
    (h : ∀ i, i ∈ (nerveEquiv ((moduleOperad.{u} : SSet.{u}).δ 0
      ((tensoredOver.proj q A).app _ e)).1 : ModuleFamily.{u}).points.2) :
    IsCoCartesianEdge (tensoredOver.proj q A) e ↔
      IsCoCartesianEdge q ((tensoredOver.toFamily q A).app _ e) := by
  have sq := IsPullback.of_hasPullback q moduleOperad.proj.{u}
  have hlift : ∀ e : (tensoredOver q A : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge q ((tensoredOver.toFamily q A).app _ e) →
        IsCoCartesianEdge (tensoredOver.proj q A) e := fun e he =>
    isCoCartesianEdge_fullSubcomplex_ι_comp _ _ e (IsCoCartesianEdge.of_isPullback sq he)
  refine ⟨fun he => ?_, hlift e⟩
  have := hq.1
  have hp := hq.of_isPullback sq
  have := hp.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (moduleOperad.{u} : SSet.{u}) := quasicategory_fullSubcomplex _
  have : InnerFibration (tensoredOver.proj q A) :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem hp.1.mem⟩
  obtain ⟨e₁, hs₁, he₁, hc₁⟩ := hq.2 (W.δ 1 ((tensoredOver.toFamily q A).app _ e))
    (q.app _ ((tensoredOver.toFamily q A).app _ e)) (δ_naturality_apply q 1 _).symm
  have hw : q.app _ ((tensoredOver.toFamily q A).app _ e) =
      moduleOperad.proj.app _ ((tensoredOver.proj q A).app _ e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e.1
  obtain ⟨e₀, hf, hr⟩ := exists_app_of_isPullback sq e₁ ((tensoredOver.proj q A).app _ e)
    (he₁.trans hw)
  have hs : (pullback q moduleOperad.proj : SSet.{u}).δ 1 e₀ =
      (pullback q moduleOperad.proj : SSet.{u}).δ 1 e.1 := by
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, hf, hs₁, δ_naturality_apply]
      rfl
    · rw [δ_naturality_apply, hr, δ_naturality_apply]
      rfl
  have hmem : e₀ ∈ (tensoredOver q A).obj (op ⦋1⦌) := by
    refine mem_fullSubcomplex_of_edge (Edge.mk' e₀) ?_ ?_
    · exact hs ▸ (vertex_mem_fullSubcomplex_iff _).1 ((tensoredOver q A : SSet.{u}).δ 1 e).2
    · refine (vertex_mem_fullSubcomplex_iff _).1 (mem_tensoredOver_of_forall ?_)
      rw [δ_naturality_apply, hr]
      exact h
  have hc : IsCoCartesianEdge q ((tensoredOver.toFamily q A).app _ ⟨e₀, hmem⟩) := by
    change IsCoCartesianEdge q ((pullback.fst q moduleOperad.proj).app _ e₀)
    rw [hf]
    exact hc₁
  exact isCoCartesianEdge_app_of_lift (r := tensoredOver.proj q A) (tensoredOver.toFamily q A)
    (e₀ := ⟨e₀, hmem⟩) he (hlift _ hc) hc (Subtype.ext hs.symm) hr

/-- The chains of the module colour go to the module colour. -/
theorem modules_extensionDiagram :
    ExtensionPlace.modules.ι ≫ extensionDiagram.{u} = SSet.const moduleOperad.module := by
  rw [← cancel_mono moduleOperad.ι]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  have hs : ∀ i, s.1.obj i ≠ ExtensionPlace.pair := fun i =>
    s.2 (SimplexCategory.const ⦋0⦌ _ i)
  refine CategoryTheory.Functor.ext (fun i => ExtensionPlace.word_of_ne_pair (hs i)) fun i j f => ?_
  exact ExtensionPlace.hom_of_ne_pair (hs i) (hs j) (leOfHom (s.1.map f))

/-- An object over the pair of the two colours belongs to the family when it is pushed into the
part at the algebra colour. -/
theorem mem_tensoredOver_pair_iff {x : (pullback q moduleOperad.proj : SSet.{u}) _⦋0⦌}
    (hx : (nerveEquiv ((pullback.snd q moduleOperad.proj).app _ x).1 : ModuleFamily.{u}) =
      ModuleFamily.actingPair) :
    x ∈ (tensoredOver q A).obj (op ⦋0⦌) ↔
      PushesInto q A ((pullback.fst q moduleOperad.proj).app _ x) := by
  refine (vertex_mem_fullSubcomplex_iff _).trans ?_
  rw [Set.mem_ofPred_eq, hx]
  refine ⟨fun h => h (0 : Fin 2) fun h' : (0 : Fin 2) = 1 => absurd h' (by decide),
    fun h i hi => ?_⟩
  obtain rfl | h' := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · exact h
  · exact absurd h' hi

/-- A diagram with values in the family is an extension exactly when its image is an action. -/
theorem isPartAction_iff (hq : IsCoCartesianFibration q)
    (k : nerve ExtensionPlace.{u} ≅ nerve ActionNode.Part.{u})
    (hk : k.inv = nerveMap ExtensionPlace.toPart.{u}.symm.monotone.functor)
    (g : nerve ExtensionPlace.{u} ⟶ (tensoredOver q A : SSet.{u}))
    (hg : g ≫ tensoredOver.proj q A = extensionDiagram) :
    IsCoCartesianEdge (tensoredOver.proj q A) (g.app _
      (ComposableArrows.mk₁ (homOfLE (by decide : ExtensionPlace.pair ≤ .projected)))) ↔
      IsPartAction q A (k.inv ≫ g ≫ tensoredOver.toFamily q A) := by
  have hgv : ∀ {n : ℕ} (s : (nerve ExtensionPlace.{u}) _⦋n⦌),
      (tensoredOver.proj q A).app _ (g.app _ s) = extensionDiagram.app _ s := fun s =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hg _) s
  have he : k.inv.app _ (edgeOfLE ActionNode.Part.pair_le_projected.{u}) =
      ComposableArrows.mk₁ (homOfLE (by decide : ExtensionPlace.pair.{u} ≤ .projected)) := by
    rw [hk]
    exact orderChain_ext fun i => by fin_cases i <;> rfl
  have hv : k.inv.app (op ⦋0⦌) (nerveEquiv.symm ActionNode.Part.pair.{u}) =
      nerveEquiv.symm ExtensionPlace.pair := by
    rw [hk]
    exact nerveEquiv.injective rfl
  have h₁ : IsCoCartesianEdge q ((k.inv ≫ g ≫ tensoredOver.toFamily q A).app _
      (edgeOfLE ActionNode.Part.pair_le_projected)) ↔ IsCoCartesianEdge q
        ((tensoredOver.toFamily q A).app _ (g.app _ (ComposableArrows.mk₁
          (homOfLE (by decide : ExtensionPlace.pair.{u} ≤ .projected))))) := by
    rw [← he]
    rfl
  refine (isCoCartesianEdge_proj_iff hq ?_).trans (h₁.symm.trans (and_iff_left ?_).symm)
  · refine Eq.mpr (congrArg (fun z : (moduleOperad.{u} : SSet.{u}) _⦋1⦌ =>
      ∀ i, i ∈ (nerveEquiv ((moduleOperad.{u} : SSet.{u}).δ 0 z).1 : ModuleFamily.{u}).points.2)
        (hgv (n := 1) _)) ?_
    exact ExtensionPlace.mem_points_of_ne_pair (s := ExtensionPlace.projected.{u}) (by exact nofun)
  · have h := (mem_tensoredOver_pair_iff (q := q) (A := A)
      (x := (g.app (op ⦋0⦌) (nerveEquiv.symm ExtensionPlace.pair)).1)
      (congrArg (fun z : (moduleOperad.{u} : SSet.{u}) _⦋0⦌ => nerveEquiv z.1)
        (hgv (n := 0) (nerveEquiv.symm ExtensionPlace.pair)))).1
      (g.app (op ⦋0⦌) (nerveEquiv.symm ExtensionPlace.pair)).2
    rw [← hv] at h
    exact h

/-- Actions lift to the family. -/
theorem exists_lift_tensoredOver
    (k : nerve ExtensionPlace.{u} ≅ nerve ActionNode.Part.{u})
    (hk : k.hom = nerveMap ExtensionPlace.toPart.{u}.monotone.functor) {T : SSet.{u}}
    (f : nerve ActionNode.Part.{u} ⊗ T ⟶ W) (hf : f ≫ q = fst _ _ ≫ partIndex)
    (hP : ∀ y, IsPartAction q A (lift (𝟙 _) (SSet.const y) ≫ f)) :
    ∃ g : nerve ExtensionPlace.{u} ⊗ T ⟶ (tensoredOver q A : SSet.{u}),
      g ≫ tensoredOver.toFamily q A = k.hom ▷ T ≫ f ∧
        g ≫ tensoredOver.proj q A = fst _ _ ≫ extensionDiagram := by
  let g₀ : nerve ExtensionPlace.{u} ⊗ T ⟶ (pullback q moduleOperad.proj : SSet.{u}) :=
    pullback.lift (k.hom ▷ T ≫ f) (fst _ _ ≫ extensionDiagram) (by
      rw [Category.assoc, hf, whiskerRight_fst_assoc, Category.assoc, extensionDiagram_proj, hk])
  have hg₁ : g₀ ≫ pullback.fst _ _ = k.hom ▷ T ≫ f := pullback.lift_fst _ _ _
  have hg₂ : g₀ ≫ pullback.snd _ _ = fst _ _ ≫ extensionDiagram := pullback.lift_snd _ _ _
  have hr : Subcomplex.range g₀ ≤ tensoredOver q A := by
    refine range_le_fullSubcomplex _ fun x => ?_
    have e₁ : (pullback.fst q moduleOperad.proj).app _ (g₀.app _ x) =
        f.app _ (k.hom.app _ x.1, x.2) := ConcreteCategory.congr_hom (NatTrans.congr_app hg₁ _) x
    have e₂ : (pullback.snd q moduleOperad.proj).app _ (g₀.app _ x) =
        extensionDiagram.app _ x.1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg₂ _) x
    refine (vertex_mem_fullSubcomplex_iff _).1 ?_
    by_cases hs : nerveEquiv x.1 = ExtensionPlace.pair
    · refine (mem_tensoredOver_pair_iff ?_).2 ?_
      · rw [e₂]
        exact congrArg ExtensionPlace.word hs
      · rw [e₁]
        have h := (hP x.2).2
        have ek : k.hom.app _ x.1 = nerveEquiv.symm ActionNode.Part.pair :=
          nerveEquiv.injective (by
            rw [hk, Equiv.apply_symm_apply]
            exact congrArg ExtensionPlace.toPart hs)
        rw [ek]
        refine (congrArg (PushesInto q A) ?_).mp h
        exact congrArg (fun z => f.app (op ⦋0⦌) (nerveEquiv.symm ActionNode.Part.pair, z))
          (const_app_zero (X := nerve ActionNode.Part.{u}) x.2
            (nerveEquiv.symm ActionNode.Part.pair))
    · refine mem_tensoredOver_of_forall ?_
      rw [e₂]
      exact ExtensionPlace.mem_points_of_ne_pair hs
  refine ⟨Subcomplex.lift g₀ hr, ?_, ?_⟩
  · rw [Subcomplex.lift_ι_assoc, hg₁]
  · rw [Subcomplex.lift_ι_assoc, hg₂]

/-- **Extensions of an identity are actions without the pushforward.** -/
theorem exists_isCentralizer_iff_partActions (hq : IsCoCartesianFibration q) (A : Set (W _⦋0⦌))
    (b : (tensoredOver q A : SSet.{u}) _⦋0⦌)
    (hb : (tensoredOver.proj q A).app _ b = moduleOperad.module)
    (y : (partActions q A ((pullback.fst q moduleOperad.proj).app _ b.1) : SSet.{u}) _⦋0⦌) :
    ∃ z : (extensions (tensoredOver.proj q A) ((tensoredOver q A : SSet.{u}).σ 0 b) :
        SSet.{u}) _⦋0⦌,
      (homVertexEquiv _ _).symm z.1 ≫ (tensoredOver q A).ι ≫ pullback.fst _ _ =
          nerveMap ExtensionPlace.toPart.{u}.monotone.functor ≫ (homVertexEquiv _ _).symm y.1 ∧
        (IsCentralizer _ _ z ↔ IsHomTerminal _ y) := by
  let k : nerve ExtensionPlace.{u} ≅ nerve ActionNode.Part.{u} :=
    { hom := nerveMap ExtensionPlace.toPart.{u}.monotone.functor
      inv := nerveMap ExtensionPlace.toPart.{u}.symm.monotone.functor
      hom_inv_id := SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s =>
        orderChain_ext fun i => ExtensionPlace.toPart.symm_apply_apply _
      inv_hom_id := SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s =>
        orderChain_ext fun i => ExtensionPlace.toPart.apply_symm_apply _ }
  have hB : ExtensionPlace.modules.ι ≫ ExtensionPlace.level ≫
      SSet.yonedaEquiv.symm ((tensoredOver q A : SSet.{u}).σ 0 b) = SSet.const b := by
    have h : SSet.yonedaEquiv.symm ((tensoredOver q A : SSet.{u}).σ 0 b) = SSet.const b :=
      SSet.yonedaEquiv.symm_apply_eq.2
        (const_app_one (A := Δ[1]) b (stdSimplex.objEquiv.symm (𝟙 _))).symm
    rw [h, comp_const, comp_const]
  refine exists_isHomTerminal_iff_of_lift (r := tensoredOver.proj q A) (q := q)
    (v₁ := extensionDiagram) (v₂ := partIndex) (P₁ := fun g => IsCoCartesianEdge _ (g.app _
      (ComposableArrows.mk₁ (homOfLE (by decide : ExtensionPlace.pair ≤ .projected)))))
    (P₂ := IsPartAction q A) (m₁ := ExtensionPlace.modules.ι) (m₂ := partModules.ι)
    (B₁ := ExtensionPlace.modules.ι ≫ ExtensionPlace.level ≫
      SSet.yonedaEquiv.symm ((tensoredOver q A : SSet.{u}).σ 0 b))
    (B₂ := SSet.const ((pullback.fst q moduleOperad.proj).app _ b.1)) k
    (tensoredOver.toFamily q A) moduleOperad.proj (fun f g => tensoredOver.hom_ext) ?_
    extensionDiagram_proj
    (Subcomplex.lift (ExtensionPlace.modules.ι ≫ k.hom) ?_) (Subcomplex.lift_ι _ _) ?_ ?_
    (Subcomplex.lift (partModules.ι ≫ k.inv) ?_) (Subcomplex.lift_ι _ _) ?_
    (isPartAction_iff hq k rfl) (exists_lift_tensoredOver k rfl) y
  · rw [Category.assoc, pullback.condition, Category.assoc]
  · refine range_le_fullSubcomplex _ fun x => ?_
    have hx : nerveEquiv x.1 ≠ ExtensionPlace.pair := (vertex_mem_fullSubcomplex_iff _).1 x.2
    exact ExtensionPlace.isModule_node hx
  · rw [hB, comp_const, const_comp]
    rfl
  · rw [hB, const_comp, hb, modules_extensionDiagram]
  · refine range_le_fullSubcomplex _ fun x => ?_
    have hx : (nerveEquiv x.1).1.IsModule := (vertex_mem_fullSubcomplex_iff _).1 x.2
    exact ExtensionPlace.ofNode_ne_pair hx
  · rw [hB, const_comp, comp_const]
    rfl

end Extensions

end ChainFactorization
