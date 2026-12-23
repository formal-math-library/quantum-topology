import Canon.CobordismSingularities.Proofs.Excision.Comparison.Configurations

/-!
# The model of families of configurations

Families of configurations with labels in a given set form a model of families, the smooth ones
being those whose members come from tuples of disjoint bordisms, provided that families with
smooth end points can be smoothed.  The continuous families of the model are the simplices of
configurations with these labels, so a simplicial set of the smooth families maps to these
simplices by a weak equivalence.

## Main definitions

* `CobordismSingularities.Excision.HasConfigSmoothing X m K`
* `CobordismSingularities.Excision.configModel`, `configContHom`

## Main results

* `CobordismSingularities.Excision.isWeakEquivalence_of_configModel`
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord CobordismLow
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k : ℕ} (X : SingularityShape n k)

/-- Roomy families of configurations with smooth end points, smooth on some faces, deform to smooth
ones, keeping them over these faces and adding no label. -/
def HasConfigSmoothing (m : ℕ) (K : Fin n → ℕ) : Prop :=
  ∀ {l : ℕ} (F : Finset (Fin (l + 1))) (v : ExtSimplex l → ConfigMember X m K), IsConfigFamily v →
    IsRoomyFamily (fun s ↦ (v s).base) → IsSmoothOnFaces n F (fun s ↦ (v s).base) →
    (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j) →
    ∃ W : ExtSimplex l × unitInterval → ConfigMember X m K, IsConfigFamily W ∧
      (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n n m K l, p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      (∀ S : Set (Σ j, X.Label j), ∀ s t, (∀ s', HasLabelsIn S (v s')) →
        HasLabelsIn S (W (s, t))) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s

variable {X}

/-- Shrinking keeps the labels. -/
theorem HasLabelsIn.shrink {m : ℕ} {K : Fin n → ℕ} {S : Set (Σ j, X.Label j)}
    {μ : ConfigMember X m K} (h : HasLabelsIn S μ) (θ : ℝ) :
    HasLabelsIn S (FieldMember.shrink θ μ) :=
  h

variable (X) in
/-- The model of families of configurations with labels in `S`. -/
def configModel (m : ℕ) (K : Fin n → ℕ) (S : Set (Σ j, X.Label j))
    (hs : HasConfigSmoothing X m K) : FamilyModel where
  Member := ConfigMember X m K
  IsFamily v := IsConfigFamily v ∧ ∀ s, HasLabelsIn S (v s)
  isFamily_comp hv φ := ⟨hv.1.comp φ, fun s ↦ hv.2 (φ s)⟩
  isFamily_glue C hC hcov hv :=
    ⟨.of_closedCover C hC hcov fun j ↦ (hv j).1, fun s ↦
      let ⟨j, hj⟩ := hcov s
      (hv j).2 ⟨s, hj⟩⟩
  IsSmooth {l} v := (IsConfigFamily v ∧ ∀ s, HasLabelsIn S (v s)) ∧
    ∃ p : StablePBordTuple n n m K l, p.toFamily.member = fun s ↦ (v s).base
  isFamily_of_isSmooth hv := hv.1
  isSmooth_comp := fun ⟨hv, p, hp⟩ f ↦
    ⟨⟨hv.1.comp ⟨_, ExtSimplex.continuous_map f⟩, fun s ↦ hv.2 _⟩, p.spatial f, by
      rw [StablePBordTuple.toFamily_spatial, ParamFamily.member_pull, hp]
      rfl⟩
  IsRoomy v := IsRoomyFamily fun s ↦ (v s).base
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink := FieldMember.shrink
  shrink_zero μ := FieldMember.ext (FamilyMember.shrink_zero μ.base) rfl
  isFamily_shrink hv θ := ⟨hv.1.shrink θ, fun s ↦ (hv.2 s).shrink (θ s)⟩
  isSmooth_shrink := fun ⟨hv, p, hp⟩ c ↦
    ⟨⟨hv.1.shrink (FamilyModel.affineMap c), fun s ↦ (hv.2 s).shrink _⟩, by
      obtain ⟨q, hq⟩ := p.exists_shrink c
      refine ⟨q, hq.trans (funext fun s ↦ ?_)⟩
      show (p.toFamily.member s).shrink _ = _
      rw [congrFun hp s]
      rfl⟩
  isRoomy_shrink_one hv := hv.1.fieldFamily.isMemberFamily.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.1.fieldFamily.isMemberFamily.isRoomyFamily_shrink hr θ
  exists_smoothing {l v} F hv hr hF := by
    have hF' : IsSmoothOnFaces n F fun s ↦ (v s).base := fun j hj l' f hf ↦ (hF j hj l' f hf).2
    obtain ⟨W₁, hW₁, h₁0, h₁r, h₁s, h₁S, h₁F⟩ := exists_configIntervals F v hv.1 hr hF'
    obtain ⟨W₂, hW₂, h₂0, h₂s, h₂r, h₂S, h₂F⟩ := hs F (fun s ↦ W₁ (s, 1))
      (hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) h₁r
      (hF'.congr fun j hj s hs ↦ congrArg FieldMember.base (h₁F j hj s 1 hs)) h₁s
    obtain ⟨W, hW, hW0, hW1, hWmem⟩ :=
      exists_concat (IsFam := fun Q _ (u : Q → ConfigMember X m K) ↦ IsConfigFamily u)
        (fun h φ ↦ h.comp φ) (fun C hC hcov h ↦ IsConfigFamily.of_closedCover C hC hcov h)
        hW₁ hW₂ h₂0
    have hlab : ∀ q, HasLabelsIn S (W q) := fun ⟨s, t⟩ ↦ by
      obtain ⟨t', h | h⟩ := hWmem s t
      · exact h ▸ h₁S S s t' (hv.2 s)
      · exact h ▸ h₂S S s t' fun s' ↦ h₁S S s' 1 (hv.2 s')
    refine ⟨W, ⟨hW, hlab⟩, fun s ↦ (hW0 s).trans (h₁0 s),
      ⟨⟨hW.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, fun s ↦ hlab _⟩, by simpa only [hW1] using h₂s⟩,
      by simpa only [hW1] using h₂r, fun j hj s t hs ↦ ?_⟩
    obtain ⟨t', h | h⟩ := hWmem s t
    · exact h.trans (h₁F j hj s t' hs)
    · exact h.trans ((h₂F j hj s t' hs).trans (h₁F j hj s 1 hs))

variable {m : HigherCat.SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {S : Set (Σ j, X.Label j)}
  {T : Local.Sub (fieldBord (configType X))}

/-- A subdiagram of bordisms with fields consists of the configurations with labels in `S`. -/
def IsConfigPartOf (S : Set (Σ j, X.Label j)) (T : Local.Sub (fieldBord (configType X))) : Prop :=
  ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord (configType X)).obj d).obj L),
    T.Mem x ↔ IsConfig (x : StructuredFamily (fieldStructure (configType X)) _ _ _) ∧
      ∀ p, (value (x : StructuredFamily (fieldStructure (configType X)) _ _ _) p).1.ofTopology ∈ S

/-- The members of a family have labels in `S` when its values do. -/
theorem hasLabelsIn_fieldMembers_iff {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} :
    (∀ s, HasLabelsIn S (fieldMembers σ s)) ↔ ∀ p, (value σ p).1.ofTopology ∈ S := by
  refine ⟨fun h p ↦ h _ _ _ (fieldMembers_value σ p.2), fun h s e v hv ↦ ?_⟩
  by_cases he : (e, s) ∈ σ.family.total
  · rw [fieldMembers_value σ he] at hv
    exact Option.some_injective _ hv ▸ h ⟨(e, s), he⟩
  · rw [(isFieldMemberFamily_fieldMembers σ).value_eq_none s e
      fun h ↦ he ((mem_fieldTuple σ).1 h)] at hv
    exact absurd hv (by simp)

variable (hT : IsConfigPartOf S T) (hs : HasConfigSmoothing X m fun i ↦ (K.unop i).len)

/-- The configurations with labels in `S` at a level are the continuous families of the model. -/
def configContHom :
    T.toDiagram.obj (m, K) ⟶ (configModel X m (fun i ↦ (K.unop i).len) S hs).cont where
  app L := ↾fun x ↦
    let σ : StructuredFamily (fieldStructure (configType X)) m (fun i ↦ (K.unop i).len) L.unop :=
      x.1
    ⟨fieldMembers σ, isConfig_iff_isConfigFamily.1 ((hT (d := (m, K)) (L := L) x.1).1 x.2).1,
      hasLabelsIn_fieldMembers_iff.2 ((hT (d := (m, K)) (L := L) x.1).1 x.2).2⟩
  naturality L M f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
    exact fieldMembers_reindex _ f.unop

/-- They are all of them. -/
theorem isIso_configContHom : IsIso (configContHom hT hs) := by
  have : ∀ L, IsIso ((configContHom hT hs).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun _ _ h ↦ Subtype.ext (fieldMembers_injective (congrArg Subtype.val h)),
      fun ⟨v, hv, hvS⟩ ↦ by
        obtain ⟨σ, hσ, rfl⟩ := exists_config_fieldMembers_eq hv
        exact ⟨⟨σ, (hT (d := (m, K)) (L := L) σ).2 ⟨hσ, hasLabelsIn_fieldMembers_iff.1 hvS⟩⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- A simplicial set of the smooth families of the model maps by a weak equivalence to the
configurations with labels in `S`, when it does so by restriction of the parameters. -/
theorem isWeakEquivalence_of_configModel {P : SSet.{0}}
    (e : P ⟶ (configModel X m (fun i ↦ (K.unop i).len) S hs).smooth) [IsIso e]
    (f : P ⟶ T.toDiagram.obj (m, K))
    (h : ∀ L p, ((configContHom hT hs).app L (f.app L p)).1 = (e.app L p).1 ∘ stdToExt) :
    Canon.IsWeakEquivalence f := by
  have := isIso_configContHom hT hs
  have h' := (Canon.IsWeakEquivalence.of_isIso e).comp
    (configModel X m (fun i ↦ (K.unop i).len) S hs).isWeakEquivalence_restrict
  rw [show e ≫ (configModel X m (fun i ↦ (K.unop i).len) S hs).restrict =
      f ≫ configContHom hT hs from
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (h L p).symm] at h'
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 h'

end CobordismSingularities.Excision
