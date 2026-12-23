import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange

/-!
# Torsors trivial on two open pieces

A torsor with sections on the pieces of an open pair is determined by the transition point of the
group on the overlap: every point occurs, and an equivariant map out of the torsor to any object
with an action is the same as its values on the two sections, related by that point.

## Main results

* `AlgebraicGeometry.SchemeTorsor.existsUnique_translation`: two points over one point of the base
  differ by a unique point of the group.
* `AlgebraicGeometry.SchemeTorsor.exists_transition`: the torsor of a transition point.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_desc_sections`: equivariant maps out of it.
* `AlgebraicGeometry.SchemeTorsor.hom_ext_sections`: invariant maps out of it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y V₀ V₁ D : Over B}

/-- Two points of a torsor over one point of the base differ by a unique point of the group. -/
theorem existsUnique_translation (P : SchemeTorsor G Y) {T : Over B} (x y : T ⟶ P.tot)
    (h : x ≫ P.proj = y ≫ P.proj) : ∃! g : T ⟶ G, lift x g ≫ P.act = y := by
  refine ⟨P.isPullback.lift y x h.symm ≫ snd _ _, ?_, fun g hg => ?_⟩
  · have e : lift x (P.isPullback.lift y x h.symm ≫ snd _ _) = P.isPullback.lift y x h.symm :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    show lift x _ ≫ P.act = y
    rw [e]
    exact P.isPullback.lift_fst _ _ _
  · have e : lift x g = P.isPullback.lift y x h.symm :=
      P.isPullback.hom_ext (by rw [IsPullback.lift_fst]; exact hg) (by simp)
    rw [← e, lift_snd]

/-- Acting moves no point of the base. -/
theorem lift_act_proj (P : SchemeTorsor G Y) {T : Over B} (x : T ⟶ P.tot) (g : T ⟶ G) :
    lift x g ≫ P.act ≫ P.proj = x ≫ P.proj := by
  rw [P.act_proj, lift_fst_assoc]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {j₀ : V₀ ⟶ Y} {j₁ : V₁ ⟶ Y} {i₀ : D ⟶ V₀} {i₁ : D ⟶ V₁}

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The translates of two sections related by a transition point agree on the overlap. -/
theorem transition_comp {X : Over B} (a : GrpObj.RightAction G X) {x₀ : V₀ ⟶ X} {x₁ : V₁ ⟶ X}
    {γ : D ⟶ G} (hx : i₁ ≫ x₁ = lift (i₀ ≫ x₀) γ ≫ a.act) :
    lift (fst D G ≫ i₀) (snd D G) ≫ lift (fst V₀ G ≫ x₀) (snd V₀ G) ≫ a.act =
      lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G) ≫
        lift (fst V₁ G ≫ x₁) (snd V₁ G) ≫ a.act := by
  simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, hx]
  rw [← a.act_mul, mul_inv_cancel_left]

/-- **The torsor with a given transition point on the overlap of two pieces.** -/
theorem exists_transition (hD : IsPullback i₀ i₁ j₀ j₁) (hV : IsOpenPair j₀ j₁) (γ : D ⟶ G) :
    ∃ (E : SchemeTorsor G Y) (e₀ : V₀ ⟶ E.tot) (e₁ : V₁ ⟶ E.tot),
      e₀ ≫ E.proj = j₀ ∧ e₁ ≫ E.proj = j₁ ∧ i₁ ≫ e₁ = lift (i₀ ≫ e₀) γ ≫ E.act := by
  have ha : IsBaseChange (trivial G D) (trivial G V₀) i₀ (lift (fst D G ≫ i₀) (snd D G)) := by
    refine .of_equivariant (by exact lift_fst _ _) ?_
    show lift (fst (D ⊗ G) G ≫ fst D G) ((fst (D ⊗ G) G ≫ snd D G) * snd (D ⊗ G) G) ≫
        lift (fst D G ≫ i₀) (snd D G) =
      lift (fst (D ⊗ G) G ≫ lift (fst D G ≫ i₀) (snd D G)) (snd (D ⊗ G) G) ≫
        lift (fst (V₀ ⊗ G) G ≫ fst V₀ G) ((fst (V₀ ⊗ G) G ≫ snd V₀ G) * snd (V₀ ⊗ G) G)
    simp [comp_lift, MonObj.comp_mul]
  have hb : IsBaseChange (trivial G D) (trivial G V₁) i₁
      (lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G)) := by
    refine .of_equivariant (by exact lift_fst _ _) ?_
    show lift (fst (D ⊗ G) G ≫ fst D G) ((fst (D ⊗ G) G ≫ snd D G) * snd (D ⊗ G) G) ≫
        lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G) =
      lift (fst (D ⊗ G) G ≫ lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G)) (snd (D ⊗ G) G) ≫
        lift (fst (V₁ ⊗ G) G ≫ fst V₁ G) ((fst (V₁ ⊗ G) G ≫ snd V₁ G) * snd (V₁ ⊗ G) G)
    simp [comp_lift, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]
  obtain ⟨E, q₀, q₁, h₀, h₁, w⟩ := IsBaseChange.exists_glue ha hb hD hV
  have hproj : ∀ {V : Over B} {j : V ⟶ Y} (q : V ⊗ G ⟶ E.tot), q ≫ E.proj = fst V G ≫ j →
      (lift (𝟙 V) 1 ≫ q) ≫ E.proj = j := fun q hq => by
    rw [Category.assoc, hq, lift_fst_assoc, Category.id_comp]
  refine ⟨E, lift (𝟙 V₀) 1 ≫ q₀, lift (𝟙 V₁) 1 ≫ q₁, hproj q₀ h₀.isPullback.w,
    hproj q₁ h₁.isPullback.w, ?_⟩
  have hact : ∀ (q : V₀ ⊗ G ⟶ E.tot) (q' : V₁ ⊗ G ⟶ E.tot),
      lift ((lift i₀ 1 : D ⟶ V₀ ⊗ G) ≫ q) γ ≫ E.act =
        (lift (lift i₀ (1 : D ⟶ G)) γ ≫ lift (fst (V₀ ⊗ G) G ≫ fst V₀ G)
          ((fst (V₀ ⊗ G) G ≫ snd V₀ G) * snd (V₀ ⊗ G) G)) ≫ q →
      lift (fst D G ≫ i₀) (snd D G) ≫ q =
        lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G) ≫ q' →
      i₁ ≫ lift (𝟙 V₁) 1 ≫ q' = lift (i₀ ≫ lift (𝟙 V₀) 1 ≫ q) γ ≫ E.act := by
    intro q q' hq hw
    have e₁ : i₁ ≫ lift (𝟙 V₁) (1 : V₁ ⟶ G) =
        lift (𝟙 D) γ ≫ lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G) := by
      simp [comp_lift, MonObj.comp_mul, GrpObj.comp_inv]
    have e₂ : i₀ ≫ lift (𝟙 V₀) (1 : V₀ ⟶ G) = lift i₀ 1 := by simp [comp_lift]
    have e₃ : lift (lift i₀ (1 : D ⟶ G)) γ ≫ lift (fst (V₀ ⊗ G) G ≫ fst V₀ G)
          ((fst (V₀ ⊗ G) G ≫ snd V₀ G) * snd (V₀ ⊗ G) G) =
        lift (𝟙 D) γ ≫ lift (fst D G ≫ i₀) (snd D G) := by
      simp [comp_lift, MonObj.comp_mul]
    rw [reassoc_of% e₁, reassoc_of% e₂, ← hw, hq, e₃, Category.assoc]
  exact hact q₀ q₁ (h₀.lift_act (lift i₀ 1) γ) w

/-- **Equivariant maps out of a torsor with sections on two pieces** are the values on the two
sections that are related by the transition point. -/
theorem existsUnique_desc_sections (E : SchemeTorsor G Y) (hD : IsPullback i₀ i₁ j₀ j₁)
    (hV : IsOpenPair j₀ j₁) {e₀ : V₀ ⟶ E.tot} {e₁ : V₁ ⟶ E.tot} (he₀ : e₀ ≫ E.proj = j₀)
    (he₁ : e₁ ≫ E.proj = j₁) {γ : D ⟶ G} (hγ : i₁ ≫ e₁ = lift (i₀ ≫ e₀) γ ≫ E.act)
    {X : Over B} (a : GrpObj.RightAction G X) (x₀ : V₀ ⟶ X) (x₁ : V₁ ⟶ X)
    (hx : i₁ ≫ x₁ = lift (i₀ ≫ x₀) γ ≫ a.act) :
    ∃! u : E.tot ⟶ X, E.act ≫ u = lift (fst E.tot G ≫ u) (snd E.tot G) ≫ a.act ∧
      e₀ ≫ u = x₀ ∧ e₁ ≫ u = x₁ := by
  have h₀ := isBaseChange_section E e₀
  have h₁ := isBaseChange_section E e₁
  rw [he₀] at h₀
  rw [he₁] at h₁
  have hp : IsOpenPair (lift (fst V₀ G ≫ e₀) (snd V₀ G) ≫ E.act)
      (lift (fst V₁ G ≫ e₁) (snd V₁ G) ≫ E.act) := h₀.isOpenPair h₁ hV
  have hR : IsPullback (lift (fst D G ≫ i₀) (snd D G))
      (lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G))
      (lift (fst V₀ G ≫ e₀) (snd V₀ G) ≫ E.act)
      (lift (fst V₁ G ≫ e₁) (snd V₁ G) ≫ E.act) := by
    refine IsBaseChange.isPullback_inter (R := trivial G D) h₀ h₁
      (.of_equivariant (by exact lift_fst _ _) ?_) (.of_equivariant (by exact lift_fst _ _) ?_)
      hD (transition_comp E.action hγ)
    · show lift (fst (D ⊗ G) G ≫ fst D G) ((fst (D ⊗ G) G ≫ snd D G) * snd (D ⊗ G) G) ≫
          lift (fst D G ≫ i₀) (snd D G) =
        lift (fst (D ⊗ G) G ≫ lift (fst D G ≫ i₀) (snd D G)) (snd (D ⊗ G) G) ≫
          lift (fst (V₀ ⊗ G) G ≫ fst V₀ G) ((fst (V₀ ⊗ G) G ≫ snd V₀ G) * snd (V₀ ⊗ G) G)
      simp [comp_lift, MonObj.comp_mul]
    · show lift (fst (D ⊗ G) G ≫ fst D G) ((fst (D ⊗ G) G ≫ snd D G) * snd (D ⊗ G) G) ≫
          lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G) =
        lift (fst (D ⊗ G) G ≫ lift (fst D G ≫ i₁) ((fst D G ≫ γ)⁻¹ * snd D G))
            (snd (D ⊗ G) G) ≫
          lift (fst (V₁ ⊗ G) G ≫ fst V₁ G) ((fst (V₁ ⊗ G) G ≫ snd V₁ G) * snd (V₁ ⊗ G) G)
      simp [comp_lift, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]
  obtain ⟨u, hu₀, hu₁⟩ := hp.exists_desc hR (lift (fst V₀ G ≫ x₀) (snd V₀ G) ≫ a.act)
    (lift (fst V₁ G ≫ x₁) (snd V₁ G) ≫ a.act) (transition_comp a hx)
  have hsec : ∀ {V : Over B} (e : V ⟶ E.tot),
      lift (𝟙 V) 1 ≫ lift (fst V G ≫ e) (snd V G) ≫ E.act = e := fun e => by
    simp [comp_lift_assoc, E.action.act_one_point]
  refine ⟨u, ⟨?_, ?_, ?_⟩, fun v ⟨hv, hv₀, hv₁⟩ => hp.hom_ext ?_ ?_⟩
  · have hpG : IsOpenPair
        (lift (fst (V₀ ⊗ G) G ≫ lift (fst V₀ G ≫ e₀) (snd V₀ G) ≫ E.act) (snd (V₀ ⊗ G) G))
        (lift (fst (V₁ ⊗ G) G ≫ lift (fst V₁ G ≫ e₁) (snd V₁ G) ≫ E.act) (snd (V₁ ⊗ G) G)) :=
      hp.of_isPullback (isPullback_map_fst _ G) (isPullback_map_fst _ G)
    have key : ∀ {V : Over B} (e : V ⟶ E.tot) (x : V ⟶ X),
        (lift (fst V G ≫ e) (snd V G) ≫ E.act) ≫ u = lift (fst V G ≫ x) (snd V G) ≫ a.act →
        lift (fst (V ⊗ G) G ≫ lift (fst V G ≫ e) (snd V G) ≫ E.act) (snd (V ⊗ G) G) ≫ E.act ≫ u =
          lift (fst (V ⊗ G) G ≫ lift (fst V G ≫ e) (snd V G) ≫ E.act) (snd (V ⊗ G) G) ≫
            lift (fst E.tot G ≫ u) (snd E.tot G) ≫ a.act := by
      intro V e x h
      have lhs : lift (fst (V ⊗ G) G ≫ lift (fst V G ≫ e) (snd V G) ≫ E.act) (snd (V ⊗ G) G) ≫
          E.act = lift (fst (V ⊗ G) G ≫ fst V G) ((fst (V ⊗ G) G ≫ snd V G) * snd (V ⊗ G) G) ≫
            lift (fst V G ≫ e) (snd V G) ≫ E.act := by
        simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
        rw [E.action.act_mul]
      rw [reassoc_of% lhs, ← Category.assoc (lift (fst V G ≫ e) (snd V G)), h, comp_lift_assoc,
        lift_fst_assoc, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc,
        Category.assoc, Category.assoc, a.act_mul]
      congr 2
      rw [← Category.assoc (lift (fst V G ≫ e) (snd V G)), h, comp_lift_assoc]
    exact hpG.hom_ext (key e₀ x₀ hu₀) (key e₁ x₁ hu₁)
  · conv_lhs => rw [← hsec e₀]
    rw [Category.assoc, hu₀]
    simp [comp_lift_assoc, a.act_one_point]
  · conv_lhs => rw [← hsec e₁]
    rw [Category.assoc, hu₁]
    simp [comp_lift_assoc, a.act_one_point]
  · rw [hu₀, Category.assoc, hv, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, hv₀]
  · rw [hu₁, Category.assoc, hv, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, hv₁]

/-- Invariant maps out of a torsor with sections on two pieces are determined on the sections. -/
theorem hom_ext_sections (E : SchemeTorsor G Y) (hD : IsPullback i₀ i₁ j₀ j₁)
    (hV : IsOpenPair j₀ j₁) {e₀ : V₀ ⟶ E.tot} {e₁ : V₁ ⟶ E.tot} (he₀ : e₀ ≫ E.proj = j₀)
    (he₁ : e₁ ≫ E.proj = j₁) {γ : D ⟶ G} (hγ : i₁ ≫ e₁ = lift (i₀ ≫ e₀) γ ≫ E.act)
    {X : Over B} {u v : E.tot ⟶ X} (hu : E.act ≫ u = fst E.tot G ≫ u)
    (hv : E.act ≫ v = fst E.tot G ≫ v) (h₀ : e₀ ≫ u = e₀ ≫ v) (h₁ : e₁ ≫ u = e₁ ≫ v) :
    u = v := by
  let a : GrpObj.RightAction G X := .ofPoints (fst X G) (fun x => lift_fst x 1)
    (fun x g h => by simp only [lift_fst])
  have ha : ∀ {T : Over B} (x : T ⟶ X) (g : T ⟶ G), lift x g ≫ a.act = x := fun x g =>
    lift_fst x g
  have hx : i₁ ≫ e₁ ≫ u = lift (i₀ ≫ e₀ ≫ u) γ ≫ a.act := by
    rw [ha, reassoc_of% hγ, hu, lift_fst_assoc, Category.assoc]
  refine (existsUnique_desc_sections E hD hV he₀ he₁ hγ a _ _ hx).unique ⟨?_, rfl, rfl⟩
    ⟨?_, h₀.symm, h₁.symm⟩
  · rw [ha, hu]
  · rw [ha, hv]

end AlgebraicGeometry.SchemeTorsor
