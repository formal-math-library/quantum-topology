/-
Morphisms between one-member families and their components.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.ThickeningPaths
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant

/-!
# One-member families

* `member`: the object of a one-member family.
* `IsKept`: a morphism of families that discards nothing; `component`: its component.
* `componentClass`: the class of paths of components of a class of paths, with its laws.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

open OperadicNerve

/-- The position of the member of a one-member family. -/
def onePos {X : Fam U hC} (h : X.1 = 1) : Fin X.1 :=
  ⟨0, h.symm ▸ Nat.one_pos⟩

theorem eq_onePos {X : Fam U hC} (h : X.1 = 1) (i : Fin X.1) : i = onePos h :=
  Fin.ext (by have := i.2; simp only [onePos]; omega)

/-- The object of a one-member family. -/
def member (X : Fam U hC) (h : X.1 = 1) : C :=
  X.2 (onePos h)

/-- A morphism of families that discards nothing. -/
def IsKept {X Y : Fam U hC} (F : X ⟶ Y) : Prop :=
  ∀ i, Fam.Hom.index F i ≠ none

theorem isKept_comp {X Y Z : Fam U hC} {F : X ⟶ Y} {G : Y ⟶ Z} (hF : IsKept F) (hG : IsKept G) :
    IsKept (F ≫ G) := fun i => by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hF i)
  rw [Fam.Hom.index_comp, hj]
  exact hG j

theorem isKept_id (X : Fam U hC) : IsKept (𝟙 X) :=
  fun _ => Option.some_ne_none _

theorem exists_component {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) {F : X ⟶ Y}
    (hF : IsKept F) :
    ∃ f : member X hX ⟶ member Y hY, F.1 (onePos hX) = Sum.inr ⟨onePos hY, f⟩ := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hF (onePos hX))
  rw [eq_onePos hY j] at hj
  exact Fam.Hom.exists_of_index_eq_some F hj

/-- The component of a morphism of one-member families that discards nothing. -/
def component {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) (F : X ⟶ Y) (hF : IsKept F) :
    member X hX ⟶ member Y hY :=
  (exists_component hX hY hF).choose

theorem apply_onePos {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) (F : X ⟶ Y) (hF : IsKept F) :
    F.1 (onePos hX) = Sum.inr ⟨onePos hY, component hX hY F hF⟩ :=
  (exists_component hX hY hF).choose_spec

theorem eq_component {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) (F : X ⟶ Y) (hF : IsKept F)
    {f : member X hX ⟶ member Y hY} (h : F.1 (onePos hX) = Sum.inr ⟨onePos hY, f⟩) :
    component hX hY F hF = f :=
  eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((apply_onePos hX hY F hF).symm.trans h))).2

theorem component_congr {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) {F G : X ⟶ Y}
    (h : F = G) (hF : IsKept F) (hG : IsKept G) :
    component hX hY F hF = component hX hY G hG := by
  subst h
  rfl

theorem component_comp {X Y Z : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) (hZ : Z.1 = 1)
    (F : X ⟶ Y) (G : Y ⟶ Z) (hF : IsKept F) (hG : IsKept G) :
    component hX hZ (F ≫ G) (isKept_comp hF hG) =
      component hX hY F hF ≫ component hY hZ G hG :=
  eq_component _ _ _ _ ((Fam.compComponent_eq_inr_iff _ _ _ _).2
    ⟨_, _, _, apply_onePos hX hY F hF, apply_onePos hY hZ G hG, rfl⟩)

theorem component_id {X : Fam U hC} (hX : X.1 = 1) :
    component hX hX (𝟙 X) (isKept_id X) = 𝟙 (member X hX) :=
  eq_component _ _ _ _ rfl

/-- The components of a continuous family are continuous. -/
theorem continuous_component {T : Type*} [TopologicalSpace T] {X Y : Fam U hC} (hX : X.1 = 1)
    (hY : Y.1 = 1) {φ : T → (X ⟶ Y)} (hφ : Continuous φ) (hk : ∀ t, IsKept (φ t)) :
    Continuous fun t => component hX hY (φ t) (hk t) := by
  refine (Topology.IsEmbedding.sigmaMk (σ := fun j : Fin Y.1 => (X.2 (onePos hX) ⟶ Y.2 j))
    (i := onePos hY)).isInducing.continuous_iff.2 ?_
  refine Topology.IsInducing.continuous_iff
    (Topology.IsEmbedding.inr (X := PUnit.{u + 1})
      (Y := Σ j : Fin Y.1, (X.2 (onePos hX) ⟶ Y.2 j))).isInducing |>.2 ?_
  refine ((continuous_apply (onePos hX)).comp (continuous_subtype_val.comp hφ)).congr fun t => ?_
  exact apply_onePos hX hY (φ t) (hk t)

/-- Discarding nothing does not change along paths. -/
theorem IsKept.of_connected {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {X Y : Fam U hC} {φ : T → (X ⟶ Y)} (hφ : Continuous φ) {t₀ : T} (h : IsKept (φ t₀)) (t : T) :
    IsKept (φ t) := by
  have e : Fam.Hom.index (φ t) = Fam.Hom.index (φ t₀) :=
    ((Fam.isLocallyConstant_hom_index X Y).comp_continuous hφ).apply_eq_of_preconnectedSpace t t₀
  exact fun i => (congrFun e i).trans_ne (h i)

theorem isKept_path {X Y : Fam U hC} {F G : X ⟶ Y} (hF : IsKept F) (γ : Path F G)
    (t : unitInterval) : IsKept (γ t) :=
  IsKept.of_connected γ.continuous (t₀ := 0) (by rw [γ.source]; exact hF) t

/-- The path of components of a path. -/
def componentPath {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) {F G : X ⟶ Y} (hF : IsKept F)
    (hG : IsKept G) (γ : Path F G) : Path (component hX hY F hF) (component hX hY G hG) where
  toFun t := component hX hY (γ t) (isKept_path hF γ t)
  continuous_toFun := continuous_component hX hY γ.continuous _
  source' := component_congr hX hY γ.source _ _
  target' := component_congr hX hY γ.target _ _

theorem componentPath_homotopic {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) {F G : X ⟶ Y}
    (hF : IsKept F) (hG : IsKept G) {γ δ : Path F G} (h : Path.Homotopic γ δ) :
    Path.Homotopic (componentPath hX hY hF hG γ) (componentPath hX hY hF hG δ) := by
  obtain ⟨H⟩ := h
  have hk : ∀ z, IsKept (H z) := fun z =>
    IsKept.of_connected H.continuous (t₀ := (0, 0)) (by rw [H.source]; exact hF) z
  exact ⟨{
    toFun := fun z => component hX hY (H z) (hk z)
    continuous_toFun := continuous_component hX hY H.continuous hk
    map_zero_left := fun t =>
      component_congr hX hY (H.apply_zero t) (hk (0, t)) (isKept_path hF γ t)
    map_one_left := fun t => component_congr hX hY (H.apply_one t) (hk (1, t)) (isKept_path hF δ t)
    prop' := fun s t ht => component_congr hX hY (H.eq_fst s ht) (hk (s, t)) (isKept_path hF γ t) }⟩

/-- The class of components of a class of paths. -/
def componentClass {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) {F G : X ⟶ Y} (hF : IsKept F)
    (hG : IsKept G) (c : Path.Homotopic.Quotient F G) :
    Path.Homotopic.Quotient (component hX hY F hF) (component hX hY G hG) :=
  Quotient.lift (fun γ => Path.Homotopic.Quotient.mk (componentPath hX hY hF hG γ))
    (fun _ _ h => Path.Homotopic.Quotient.eq.2 (componentPath_homotopic hX hY hF hG h)) c

theorem componentClass_trans {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) {F G H : X ⟶ Y}
    (hF : IsKept F) (hG : IsKept G) (hH : IsKept H) (c : Path.Homotopic.Quotient F G)
    (c' : Path.Homotopic.Quotient G H) :
    componentClass hX hY hF hH (c.trans c') =
      (componentClass hX hY hF hG c).trans (componentClass hX hY hG hH c') := by
  induction c using Quotient.ind with | _ γ =>
  induction c' using Quotient.ind with | _ δ =>
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => ?_)
  simp only [componentPath, Path.trans_apply, Path.coe_mk_mk]
  split_ifs <;> rfl

theorem componentClass_refl {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) {F : X ⟶ Y}
    (hF : IsKept F) : componentClass hX hY hF hF (.refl F) = .refl _ :=
  Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

theorem componentClass_cast {X Y : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) {F G F' G' : X ⟶ Y}
    (hF : IsKept F) (hG : IsKept G) (hF' : IsKept F') (hG' : IsKept G') (eF : F' = F)
    (eG : G' = G) (c : Path.Homotopic.Quotient F G) :
    componentClass hX hY hF' hG' (c.cast eF eG) =
      (componentClass hX hY hF hG c).cast (component_congr hX hY eF hF' hF)
        (component_congr hX hY eG hG' hG) := by
  subst eF eG
  induction c using Quotient.ind
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

/-- Composition on classes of paths of morphisms. -/
def homClassComp {A B D : C} (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    {a a' : A ⟶ B} {b b' : B ⟶ D} (α : Path.Homotopic.Quotient a a')
    (β : Path.Homotopic.Quotient b b') : Path.Homotopic.Quotient (a ≫ b) (a' ≫ b') :=
  (Path.Homotopic.prod α β).map ⟨fun z => z.1 ≫ z.2, hC A B D⟩

theorem componentClass_classComp {X Y Z : Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1) (hZ : Z.1 = 1)
    {F F' : X ⟶ Y} {G G' : Y ⟶ Z} (hF : IsKept F) (hF' : IsKept F') (hG : IsKept G)
    (hG' : IsKept G') (c : Path.Homotopic.Quotient F F') (c' : Path.Homotopic.Quotient G G') :
    componentClass hX hZ (isKept_comp hF hG) (isKept_comp hF' hG') (classComp c c') =
      (homClassComp hC (componentClass hX hY hF hF' c) (componentClass hY hZ hG hG' c')).cast
        (component_comp hX hY hZ F G hF hG) (component_comp hX hY hZ F' G' hF' hG') := by
  induction c using Quotient.ind with | _ γ =>
  induction c' using Quotient.ind with | _ δ =>
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => ?_)
  exact component_comp hX hY hZ (γ t) (δ t) (isKept_path hF γ t) (isKept_path hG δ t)

end FactorizationHomology.Bridge

end
