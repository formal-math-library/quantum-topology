import Canon.AlgebraicGeometry.IndCoh.Hochschild
import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory.Regular
import Canon.Lemmas.ComplementaryLemmas.IndCoh.Mates
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

section Groupoids

universe w' u' v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial AlgebraicGeometry
open InfinityCat (AreNaturallyEquivalent)

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}

namespace SpaceNerve

variable {Z G : C} (Γ : SpaceNerve Z G)

/-- The identity arrow of an object starts there. -/
theorem unit_src : Γ.unit ≫ Γ.src = 𝟙 Z := by
  have h : Γ.nerve.σ 0 ≫ Γ.nerve.δ 1 = 𝟙 _ := Γ.nerve.δ_comp_σ_succ (i := (0 : Fin 1))
  simp [unit, src, reassoc_of% h]

/-- The identity arrow of an object ends there. -/
theorem unit_tgt : Γ.unit ≫ Γ.tgt = 𝟙 Z := by
  have h : Γ.nerve.σ 0 ≫ Γ.nerve.δ 0 = 𝟙 _ := Γ.nerve.δ_comp_σ_self (i := (0 : Fin 1))
  simp [unit, tgt, reassoc_of% h]

/-- The first arrow of a composable pair ends where the second one starts. -/
theorem fst_tgt : Γ.fst ≫ Γ.tgt = Γ.snd ≫ Γ.src := by
  have h : Γ.nerve.δ 2 ≫ Γ.nerve.δ 0 = Γ.nerve.δ 0 ≫ Γ.nerve.δ 1 :=
    Γ.nerve.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _)
  simp [fst, tgt, snd, src, reassoc_of% h]

/-- A composite starts where the first arrow starts. -/
theorem comp_src : Γ.comp ≫ Γ.src = Γ.fst ≫ Γ.src := by
  have h : Γ.nerve.δ 2 ≫ Γ.nerve.δ 1 = Γ.nerve.δ 1 ≫ Γ.nerve.δ 1 :=
    Γ.nerve.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl
  simp [fst, src, comp, reassoc_of% h]

/-- A composite ends where the second arrow ends. -/
theorem comp_tgt : Γ.comp ≫ Γ.tgt = Γ.snd ≫ Γ.tgt := by
  have h : Γ.nerve.δ 1 ≫ Γ.nerve.δ 0 = Γ.nerve.δ 0 ≫ Γ.nerve.δ 0 :=
    Γ.nerve.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl
  simp [snd, tgt, comp, reassoc_of% h]

/-- The nerve of an ordinary category, whose spaces are sets. -/
abbrev ofCategory (J : Type u) [SmallCategory J] : SpaceNerve J (ComposableArrows J 1) where
  nerve := CategoryTheory.nerve J
  objects := nerveEquiv.toIso
  arrows := Iso.refl _

variable {J : Type u} [SmallCategory J] {x y z : J} (f : x ⟶ y) (g : y ⟶ z)

/-- The source of an arrow of an ordinary category. -/
theorem src_ofCategory : (ofCategory J).src (ComposableArrows.mk₁ f) = x :=
  rfl

/-- The target of an arrow of an ordinary category. -/
theorem tgt_ofCategory : (ofCategory J).tgt (ComposableArrows.mk₁ f) = y :=
  rfl

/-- The first arrow of a composable pair in an ordinary category. -/
theorem fst_ofCategory :
    (ofCategory J).fst (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ f :=
  nerve.δ₂_mk₂_eq f g

/-- The second arrow of a composable pair in an ordinary category. -/
theorem snd_ofCategory :
    (ofCategory J).snd (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ g :=
  nerve.δ₀_mk₂_eq f g

/-- The composite of a composable pair in an ordinary category. -/
theorem comp_ofCategory :
    (ofCategory J).comp (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ (f ≫ g) :=
  nerve.δ₁_mk₂_eq f g

/-- The nerve with only identity arrows. -/
def discrete (Z : C) : SpaceNerve Z Z where
  nerve := (SimplicialObject.const C).obj Z
  objects := Iso.refl Z
  arrows := Iso.refl Z

/-- Over the nerve with only identity arrows all structure maps are identities. -/
theorem discrete_eq_id (Z : C) : (discrete Z).src = 𝟙 Z ∧ (discrete Z).tgt = 𝟙 Z ∧
    (discrete Z).unit = 𝟙 Z ∧ (discrete Z).fst = 𝟙 Z ∧ (discrete Z).snd = 𝟙 Z ∧
    (discrete Z).comp = 𝟙 Z := by
  have h : 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z = 𝟙 Z := by simp
  have h' : 𝟙 Z ≫ 𝟙 Z = 𝟙 Z := by simp
  exact ⟨h, h, h, h', h', h'⟩

end SpaceNerve

namespace SheafOperations

variable {S : SheafCategories.{w'} C V μ} (T : SheafOperations S)

/-- The direct image along an identity is the identity. -/
theorem push_id (X : C) : AreNaturallyEquivalent (𝟙 _) (T.push (𝟙 X)) := by
  have h := T.adj (𝟙 X)
  rw [op_id, S.pullback_id] at h
  exact areNaturallyEquivalent_of_adjunction (Bicategory.Adjunction.id _) h

/-- A square of identities satisfies base change. -/
theorem hasBaseChange_id (X : C) :
    T.HasBaseChange (g' := 𝟙 X) (f' := 𝟙 X) (f := 𝟙 X) (g := 𝟙 X) rfl :=
  @isIso_mateEquiv_of_eq_id _ _ _ _ _ _ _ _ _ _ _ _
    (congrArg ObjectProperty.homMk (S.pullback_id (op X)))
    (congrArg ObjectProperty.homMk (S.pullback_id (op X))) _
    (@Iso.isIso_hom _ (Bicategory.homCategory _ _) _ _
      (@eqToIso _ (Bicategory.homCategory _ _) _ _ rfl))

/-- The nerve with only identity arrows is that of a groupoid. -/
theorem isGroupoid_discrete (Z : C) : (SpaceNerve.discrete Z).IsGroupoid T :=
  fun _ _ _ _ _ _ => T.hasBaseChange_id Z

/-- Inverse and direct images along identities do not change the tensor product. -/
theorem tensor_of_eq_id {Z : C} {a b c : Z ⟶ Z} (ha : a = 𝟙 Z) (hb : b = 𝟙 Z) (hc : c = 𝟙 Z) :
    AreNaturallyEquivalent (T.monoidal Z).tensor
      ((S.pullback a.op ⊗ₘ S.pullback b.op) ≫ (T.monoidal Z).tensor ≫ T.push c) := by
  subst ha hb hc
  rw [op_id, S.pullback_id, id_tensorHom_id, Category.id_comp]
  simpa using (T.push_id Z).comp_left (T.monoidal Z).tensor

/-- Convolution over the groupoid with only identity arrows is the tensor product. -/
theorem convolution_discrete (Z : C) :
    AreNaturallyEquivalent (T.monoidal Z).tensor ((SpaceNerve.discrete Z).convolution T) :=
  have ⟨_, _, _, h₁, h₂, h₃⟩ := SpaceNerve.discrete_eq_id Z
  T.tensor_of_eq_id h₁ h₂ h₃

/-- The groupoid with only identity arrows acts by the tensor product. -/
theorem action_discrete (Z : C) :
    AreNaturallyEquivalent (T.monoidal Z).tensor ((SpaceNerve.discrete Z).action T) := by
  obtain ⟨h₁, h₂, -⟩ := SpaceNerve.discrete_eq_id Z
  have h := T.tensor_of_eq_id (rfl : 𝟙 Z = _) h₂ h₁
  rwa [op_id, S.pullback_id, id_tensorHom] at h

end SheafOperations

section IndCoh

variable {S : SheafCategories.{w'} C V μ} {T : SheafOperations S}

/-- If a functor is bijective on the maps into two objects, and carries these to isomorphic objects,
then they are isomorphic. -/
theorem nonempty_iso_of_bijective_map {A B : Type*} [Category* A] [Category* B] (Φ : A ⥤ B)
    {N N' : A} (h : ∀ M ∈ ({N, N'} : Set A), (Φ.map : (M ⟶ N) → _).Bijective)
    (h' : ∀ M ∈ ({N, N'} : Set A), (Φ.map : (M ⟶ N') → _).Bijective) (i : Φ.obj N ≅ Φ.obj N') :
    Nonempty (N ≅ N') := by
  obtain ⟨f, hf⟩ := (h' N (by simp)).2 i.hom
  obtain ⟨g, hg⟩ := (h N' (by simp)).2 i.inv
  exact ⟨⟨f, g, (h N (by simp)).1 (by simp [hf, hg]), (h' N' (by simp)).1 (by simp [hf, hg])⟩⟩

/-- An ind-coherent sheaf that `Ψ` determines is determined by its image under `Ψ`. -/
theorem IsDeterminedByPsi.nonempty_iso {X : C} {N N' : (S.indCoh (op X)).carrier _⦋0⦌}
    (hN : IsDeterminedByPsi S N) (hN' : IsDeterminedByPsi S N')
    {e : SSet.Edge ((S.psi (op X)).app _ N) ((S.psi (op X)).app _ N')}
    (he : InfinityCat.IsInvertibleEdge e) :
    Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _) N ≅
      SSet.Truncated.HomotopyCategory.mk N') := by
  have := (S.qc (op X)).isStable.1
  have := (SSet.isInvertibleEdge_iff_isIso_homMk e).1
    ((InfinityCat.isInvertibleEdge_iff_edge e).1 he)
  let i := asIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)
  refine nonempty_iso_of_bijective_map (SSet.hoFunctor.map (S.psi (op X))).toFunctor ?_ ?_ i
  · rintro _ (rfl | rfl)
    exacts [hN _, hN _]
  · rintro _ (rfl | rfl)
    exacts [hN' _, hN' _]

/-- The direct images of a coherent sheaf along a map are determined up to isomorphism. -/
theorem SheafOperations.IsIndCohPush.nonempty_iso {X Y : C} {f : X ⟶ Y}
    {p p' : (S.indCoh (op X)).carrier ⟶ (S.indCoh (op Y)).carrier} (hp : T.IsIndCohPush f p)
    (hp' : T.IsIndCohPush f p') {F : (S.indCoh (op X)).carrier _⦋0⦌} (hF : S.isCoh F) :
    Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _) (p.app _ F) ≅
      SSet.Truncated.HomotopyCategory.mk (p'.app _ F)) := by
  have := (S.qc (op Y)).isStable.1
  obtain ⟨e, he⟩ := (hp.comp_psi.trans hp'.comp_psi.symm).exists_edge F
  exact (hp.isDeterminedByPsi hF).nonempty_iso (hp'.isDeterminedByPsi hF) he

/-- The identity preserves finite limits and small colimits. -/
theorem isContinuousExact_id (X : SSet.{u'}) : SSet.IsContinuousExact.{w'} (𝟙 X) := by
  refine ⟨fun K _ p c hc => ?_, fun K _ p c hc => ?_⟩
  · have key : ∀ G : X.op ⟶ X.op, G = 𝟙 _ → SSet.MapsToColimit G c := by
      rintro G rfl
      rw [SSet.MapsToColimit, Category.comp_id]
      exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
    exact key _ (SSet.opFunctor.map_id X)
  · rw [SSet.MapsToColimit, Category.comp_id]
    exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩

variable (T) in
/-- The direct image of ind-coherent sheaves along an identity is the identity. -/
theorem SheafOperations.isIndCohPush_of_eq_id {X : C}
    (h : ∀ F : (S.indCoh (op X)).carrier _⦋0⦌, S.isCoh F → IsDeterminedByPsi S F) {f : X ⟶ X}
    (hf : f = 𝟙 X) : T.IsIndCohPush f (𝟙 _) where
  isContinuousExact := isContinuousExact_id _
  comp_psi := by simpa [hf] using (T.push_id X).comp_left (S.psi (op X))
  isDeterminedByPsi hF := h _ hF

end IndCoh

end ComplementaryLemmas

namespace AlgebraicGeometry.SheafCategories

open ComplementaryLemmas

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w'} C V μ}

/-- The tensor product on `QC(Z)`, and its action on itself, is the convolution of the groupoid with
only identity arrows. -/
def GroupoidConvolution.discrete (T : SheafOperations S) (Z : C) :
    S.GroupoidConvolution Z Z where
  operations := T
  groupoid := .discrete Z
  isGroupoid := T.isGroupoid_discrete Z
  conv := T.monoidal Z
  conv_bilinear := T.bilinear Z
  conv_tensor := T.convolution_discrete Z
  conv_unit := by
    rw [(SpaceNerve.discrete_eq_id Z).2.2.1]
    exact (T.push_id Z).exists_edge (T.monoidal Z).unit
  act := (T.monoidal Z).regularAction
  act_bilinear := T.bilinear Z
  act_act := T.action_discrete Z

namespace GroupoidConvolution

variable {Z G : C} (Γ Γ' : S.GroupoidConvolution Z G)

/-- The product of two sheaves on `G`. -/
theorem exists_edge_conv (F F' : (S.qc (op G)).carrier _⦋0⦌) :
    ∃ e : SSet.Edge (Γ.conv.tensor.app _ (F, F')) ((Γ.operations.push Γ.groupoid.comp).app _
      ((Γ.operations.monoidal Γ.groupoid.pairs).tensor.app _
        ((S.pullback Γ.groupoid.fst.op).app _ F, (S.pullback Γ.groupoid.snd.op).app _ F'))),
      InfinityCat.IsInvertibleEdge e :=
  Γ.conv_tensor.exists_edge (F, F')

/-- A groupoid has only one convolution and one action, up to natural equivalence. -/
theorem areNaturallyEquivalent (h : Γ.operations = Γ'.operations) (h' : Γ.groupoid = Γ'.groupoid) :
    AreNaturallyEquivalent Γ.conv.tensor Γ'.conv.tensor ∧
      AreNaturallyEquivalent Γ.act.act Γ'.act.act := by
  have := (S.qc (op G)).isStable.1
  have := (S.qc (op Z)).isStable.1
  exact ⟨Γ.conv_tensor.trans (h ▸ h' ▸ Γ'.conv_tensor.symm),
    Γ.act_act.trans (h ▸ h' ▸ Γ'.act_act.symm)⟩

/-- Over the groupoid with only identity arrows the tensor product is the only convolution. -/
theorem areNaturallyEquivalent_tensor (Γ : S.GroupoidConvolution Z Z)
    (h : Γ.groupoid = .discrete Z) :
    AreNaturallyEquivalent Γ.conv.tensor (Γ.operations.monoidal Z).tensor :=
  (Γ.areNaturallyEquivalent (discrete Γ.operations Z) rfl h).1

end GroupoidConvolution

/-- Inverse images along identities do not change a functor of two variables. -/
theorem shriek_of_eq_id {Z : C} {a b : Z ⟶ Z} (ha : a = 𝟙 Z) (hb : b = 𝟙 Z)
    {t t' : (S.indCoh (op Z)).carrier ⊗ (S.indCoh (op Z)).carrier ⟶ (S.indCoh (op Z)).carrier}
    (ht : t = t') :
    AreNaturallyEquivalent t ((S.shriek a.op ⊗ₘ S.shriek b.op) ≫ t' ≫ 𝟙 _) := by
  subst ha hb ht
  rw [op_id, S.shriek_id, id_tensorHom_id, Category.id_comp, Category.comp_id]
  exact InfinityCat.areNaturallyEquivalent_refl t

/-- The tensor product `⊗^!` on `IndCoh(Z)`, if it is a monoidal structure with the dualizing complex
as unit, is the convolution of the groupoid with only identity arrows. -/
def IndCohGroupoidConvolution.discrete (T : SheafOperations S) {Z base : C}
    (P : ExteriorProduct T Z) (hb : Limits.IsTerminal base)
    (h : ∀ F : (S.indCoh (op Z)).carrier _⦋0⦌, S.isCoh F → IsDeterminedByPsi S F)
    (m : SSet.MonoidalData (S.indCoh (op Z)).carrier) (hm : m.tensor = P.tensor)
    (hm' : (S.indCoh (op Z)).IsBilinear (S.indCoh (op Z)) m.tensor)
    (hω : ∃ e : SSet.Edge m.unit (S.dualizing (hb.from Z)
      ((S.xi (op base)).app _ (T.monoidal base).unit)), InfinityCat.IsInvertibleEdge e) :
    S.IndCohGroupoidConvolution Z Z where
  operations := T
  groupoid := .discrete Z
  isGroupoid := T.isGroupoid_discrete Z
  boxPairs := P
  boxArrows := P
  compPush := 𝟙 (S.indCoh (op Z)).carrier
  isIndCohPush_compPush := T.isIndCohPush_of_eq_id h (SpaceNerve.discrete_eq_id Z).2.2.2.2.2
  conv := m
  conv_bilinear := hm'
  conv_tensor := shriek_of_eq_id (SpaceNerve.discrete_eq_id Z).2.2.2.1
    (SpaceNerve.discrete_eq_id Z).2.2.2.2.1 hm
  unitPush := 𝟙 _
  isIndCohPush_unitPush := T.isIndCohPush_of_eq_id h (SpaceNerve.discrete_eq_id Z).2.2.1
  adj := by
    rw [(SpaceNerve.discrete_eq_id Z).2.2.1, op_id, S.shriek_id]
    exact Bicategory.Adjunction.id _
  base := base
  isTerminalBase := hb
  conv_unit := hω
  srcPush := 𝟙 _
  isIndCohPush_srcPush := T.isIndCohPush_of_eq_id h (SpaceNerve.discrete_eq_id Z).1
  act := m.regularAction
  act_bilinear := hm'
  act_act := by
    have h := shriek_of_eq_id (rfl : 𝟙 Z = _) (SpaceNerve.discrete_eq_id Z).2.1 hm
    rwa [op_id, S.shriek_id, id_tensorHom] at h

end AlgebraicGeometry.SheafCategories

end Groupoids
