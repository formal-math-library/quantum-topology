/-
The associator spaces of a tetrahedron whose two lowest vertices change places.
-/
import Canon.DouglasReutter.State
import Canon.Lemmas.Bicategory.Semistrict.BackTraceLeft
import Canon.Lemmas.Bicategory.Semistrict.Word.Planar
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Mate
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Triangle

/-!
# Exchanging the two lowest vertices of a tetrahedron

Exchanging the first two vertices of a tetrahedron replaces the two triangles on their edge by
the bends of their adjoints and exchanges the other two.  The two associations become the bends
of the two sides of the mate of the old square, so mates followed by bending carry each
associator space to the new one of the opposite sign, linearly and keeping the trace of
composites.

## Main definitions

* `DouglasReutter.Reorder.SwapIso`: the isomorphism on a triangle.
* `DouglasReutter.Reorder.swapPos`, `swapNeg`: the equivalences of associator spaces.

## Main results

* `DouglasReutter.Reorder.backTrace_swapNeg_swapPos`: they keep the trace of composites.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

section Linear

variable (k : Type w') [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [LocallyLinear k B] (P : Bicategory.PlanarPivotal B) {a b c d : B} {n : a ⟶ b} {p : b ⟶ d}
  {z : a ⟶ c} {t : c ⟶ d}

/-- Taking mates is linear. -/
noncomputable def mateLinear : (z ≫ t ⟶ n ≫ p) ≃ₗ[k] (P.dual n ≫ z ⟶ p ≫ P.dual t) :=
  { mateEquiv (P.adj n) (P.adj t) with
    toFun := mate P
    map_add' := fun α β => by
      simp only [mate, Bicategory.mateEquiv_apply', bicategoricalComp,
        LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k),
        Preadditive.add_comp, Preadditive.comp_add]
    map_smul' := fun r α => by
      simp only [mate, Bicategory.mateEquiv_apply', bicategoricalComp,
        LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, RingHom.id_apply] }

/-- Taking mates in the opposite direction is linear. -/
noncomputable def comateLinear : (n ≫ p ⟶ z ≫ t) ≃ₗ[k] (p ≫ P.dual t ⟶ P.dual n ≫ z) :=
  { (mateEquiv (coAdj P n) (coAdj P t)).symm with
    toFun := comate P
    map_add' := fun α β => by
      simp only [comate, Bicategory.mateEquiv_symm_apply', bicategoricalComp,
        LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k),
        Preadditive.add_comp, Preadditive.comp_add]
    map_smul' := fun r α => by
      simp only [comate, Bicategory.mateEquiv_symm_apply', bicategoricalComp,
        LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, RingHom.id_apply] }

end Linear

variable {M : SemistrictMonoidal B}

/-- The first factor `t □ c` of an association, from `a □ b □ c`. -/
def frontFace {a b e : B} (t : M.tensorObj a b ⟶ e) (c : B) :
    M.tensorObj a (M.tensorObj b c) ⟶ M.tensorObj e c :=
  eqToHom (M.tensorObj_assoc a b c).symm ≫ (M.tensorRight c).obj t

/-- The first association through its first factor. -/
theorem assocLeft_eq {a b c e g : B} (t₀₁₂ : M.tensorObj a b ⟶ e) (t₀₂₃ : M.tensorObj e c ⟶ g) :
    assocLeft M t₀₁₂ t₀₂₃ = frontFace t₀₁₂ c ≫ t₀₂₃ :=
  (Strict.assoc _ _ _).symm

/-- The 1-morphism of the first factor. -/
theorem frontFace_heq {a b e : B} (t : M.tensorObj a b ⟶ e) (c : B) :
    HEq (frontFace t c) ((M.tensorRight c).obj t) :=
  eqToHom_comp_hom_heq _ _

variable {P : M.PlanarPivotal}

/-- The adjoint of the first factor. -/
theorem dual_frontFace_heq {a b e : B} (t : M.tensorObj a b ⟶ e) (c : B) :
    HEq (P.dual (frontFace t c)) ((M.tensorRight c).obj (P.dual t)) :=
  (P.toPlanarPivotal.dual_heq (M.tensorObj_assoc a b c).symm rfl (frontFace_heq t c)).trans
    (heq_of_eq (P.dual_tensorRight c t))

variable (S : Pivotal P)

/-- A triangle `g` of the exchanged order belongs to `t`. -/
abbrev SwapIso {A X Y : B} (t : M.tensorObj A X ⟶ Y)
    (g : M.tensorObj (S.dualObj A) Y ⟶ X) : Type w :=
  g ≅ swapTri S t

variable {a b c e f g : B}

/-- The bend of a composite with a 1-morphism tensored by `A` is the bend followed by it. -/
def bendPostIso (A : B) {X X' Y : B} (q : Y ⟶ M.tensorObj A X) (r : X ⟶ X') :
    (swapBend S A X' Y).obj (q ≫ (M.tensorLeft A).obj r) ≅ (swapBend S A X Y).obj q ≫ r :=
  eqToIso ((congrArg (· ≫ _) (M.tensorLeft_comp _ _ _)).trans (Strict.assoc _ _ _)) ≪≫
    whiskerLeftIso _ (foldSlide S A r) ≪≫ eqToIso (Strict.assoc _ _ _).symm

/-- The first factor of the exchanged order is the bend of the adjoint of the old one. -/
theorem frontFace_swapTri (t : M.tensorObj a b ⟶ e) (c : B) :
    frontFace (swapTri S t) c =
      (swapBend S a (M.tensorObj b c) (M.tensorObj e c)).obj (P.dual (frontFace t c)) := by
  refine eq_of_heq ((frontFace_heq _ _).trans ?_)
  refine (heq_of_eq (M.tensorRight_comp _ _ _)).trans (comp_heq_comp (M.tensorObj_assoc _ _ _)
    ((M.tensorObj_assoc _ _ _).trans (congrArg _ (M.tensorObj_assoc a b c))) rfl ?_
    (tensorRight_swapFold_heq S a b c))
  exact (M.tensorLeft_tensorRight_obj _ _ _).symm.trans
    (M.tensorLeft_obj_congr rfl rfl (M.tensorObj_assoc a b c) (dual_frontFace_heq t c).symm)

variable {t₀₁₂ : M.tensorObj a b ⟶ e} {g₀₁₂ : M.tensorObj (S.dualObj a) e ⟶ b}

/-- The first factor along the isomorphism of a triangle. -/
def frontFaceIso (c₀₁₂ : SwapIso S t₀₁₂ g₀₁₂) (c : B) :
    frontFace g₀₁₂ c ≅
      (swapBend S a (M.tensorObj b c) (M.tensorObj e c)).obj (P.dual (frontFace t₀₁₂ c)) :=
  whiskerLeftIso _ ((M.tensorRight c).mapIso c₀₁₂) ≪≫ eqToIso (frontFace_swapTri S t₀₁₂ c)

variable (t₀₂₃ : M.tensorObj e c ⟶ g) (t₁₂₃ : M.tensorObj b c ⟶ f)
  {t₀₁₃ : M.tensorObj a f ⟶ g} {g₀₁₃ : M.tensorObj (S.dualObj a) g ⟶ f}

/-- The new first association is the bend of one side of the mate. -/
def swapLeftIso (c₀₁₂ : SwapIso S t₀₁₂ g₀₁₂) :
    assocLeft M g₀₁₂ t₁₂₃ ≅ (swapBend S a f (M.tensorObj e c)).obj
      (P.dual (frontFace t₀₁₂ c) ≫ (M.tensorLeft a).obj t₁₂₃) :=
  eqToIso (assocLeft_eq g₀₁₂ t₁₂₃) ≪≫ whiskerRightIso (frontFaceIso S c₀₁₂ c) t₁₂₃ ≪≫
    (bendPostIso S a _ t₁₂₃).symm

/-- The new second association is the bend of the other side of the mate. -/
def swapRightIso (c₀₁₃ : SwapIso S t₀₁₃ g₀₁₃) :
    assocRight M t₀₂₃ g₀₁₃ ≅
      (swapBend S a f (M.tensorObj e c)).obj (t₀₂₃ ≫ P.dual t₀₁₃) :=
  whiskerLeftIso _ c₀₁₃ ≪≫
    eqToIso ((congrArg (· ≫ _) (M.tensorLeft_comp _ _ _)).trans (Strict.assoc _ _ _)).symm

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k)

/-- Bending by `e_{A#}` as a linear equivalence of 2-morphisms. -/
noncomputable def swapBendEquiv {A X Y : B} (q q' : Y ⟶ M.tensorObj A X) :
    (q ⟶ q') ≃ₗ[k] ((swapBend S A X Y).obj q ⟶ (swapBend S A X Y).obj q') :=
  have := h.locallyLinear
  have := isEquivalence_swapBend S (A := A) (X := X) (Y := Y)
  LinearEquiv.ofBijective
    { toFun := (swapBend S A X Y).map
      map_add' := fun α β => (congrArg (· ▷ swapFold S A X) (h.tensorLeft_map_add _ α β)).trans
        (LocallyLinear.add_whiskerRight (k := k) _ _ _)
      map_smul' := fun r α => (congrArg (· ▷ swapFold S A X) (h.tensorLeft_map_smul _ r α)).trans
        (LocallyLinear.smul_whiskerRight _ _ _) }
    ((Functor.FullyFaithful.ofFullyFaithful (swapBend S A X Y)).map_bijective q q')

/-- The negative associator space goes to the new positive one. -/
noncomputable def swapPos (c₀₁₂ : SwapIso S t₀₁₂ g₀₁₂) (c₀₁₃ : SwapIso S t₀₁₃ g₀₁₃) :
    (assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) ≃ₗ[k]
      (assocLeft M g₀₁₂ t₁₂₃ ⟶ assocRight M t₀₂₃ g₀₁₃) :=
  have := h.locallyLinear
  (Linear.homCongr k (Iso.refl _) (eqToIso (assocLeft_eq t₀₁₂ t₀₂₃))).trans
    ((mateLinear k P.toPlanarPivotal).trans ((swapBendEquiv S h _ _).trans
      (Linear.homCongr k (swapLeftIso S t₁₂₃ c₀₁₂).symm (swapRightIso S t₀₂₃ c₀₁₃).symm)))

/-- The positive associator space goes to the new negative one. -/
noncomputable def swapNeg (c₀₁₂ : SwapIso S t₀₁₂ g₀₁₂) (c₀₁₃ : SwapIso S t₀₁₃ g₀₁₃) :
    (assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃) ≃ₗ[k]
      (assocRight M t₀₂₃ g₀₁₃ ⟶ assocLeft M g₀₁₂ t₁₂₃) :=
  have := h.locallyLinear
  (Linear.homCongr k (eqToIso (assocLeft_eq t₀₁₂ t₀₂₃)) (Iso.refl _)).trans
    ((comateLinear k P.toPlanarPivotal).trans ((swapBendEquiv S h _ _).trans
      (Linear.homCongr k (swapRightIso S t₀₂₃ c₀₁₃).symm (swapLeftIso S t₁₂₃ c₀₁₂).symm)))

variable (c₀₁₂ : SwapIso S t₀₁₂ g₀₁₂) (c₀₁₃ : SwapIso S t₀₁₃ g₀₁₃)

/-- The value of `swapPos`. -/
theorem swapPos_apply (α : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    swapPos S t₀₂₃ t₁₂₃ h c₀₁₂ c₀₁₃ α = (swapLeftIso S t₁₂₃ c₀₁₂).hom ≫
      (swapBend S a f (M.tensorObj e c)).map
        (mate P.toPlanarPivotal (α ≫ eqToHom (assocLeft_eq t₀₁₂ t₀₂₃))) ≫
      (swapRightIso S t₀₂₃ c₀₁₃).inv := by
  change ((swapLeftIso S t₁₂₃ c₀₁₂).hom ≫ (swapBend S a f (M.tensorObj e c)).map
      (mate P.toPlanarPivotal ((𝟙 _ ≫ α) ≫ eqToHom (assocLeft_eq t₀₁₂ t₀₂₃)))) ≫
    (swapRightIso S t₀₂₃ c₀₁₃).inv = _
  exact (Category.assoc _ _ _).trans (congrArg (fun x => _ ≫ (swapBend S a f _).map
    (mate P.toPlanarPivotal (x ≫ eqToHom (assocLeft_eq t₀₁₂ t₀₂₃))) ≫ _) (Category.id_comp α))

/-- The value of `swapNeg`. -/
theorem swapNeg_apply (β : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃) :
    swapNeg S t₀₂₃ t₁₂₃ h c₀₁₂ c₀₁₃ β = (swapRightIso S t₀₂₃ c₀₁₃).hom ≫
      (swapBend S a f (M.tensorObj e c)).map
        (comate P.toPlanarPivotal (eqToHom (assocLeft_eq t₀₁₂ t₀₂₃).symm ≫ β)) ≫
      (swapLeftIso S t₁₂₃ c₀₁₂).inv := by
  change ((swapRightIso S t₀₂₃ c₀₁₃).hom ≫ (swapBend S a f (M.tensorObj e c)).map
      (comate P.toPlanarPivotal ((eqToHom (assocLeft_eq t₀₁₂ t₀₂₃).symm ≫ β) ≫ 𝟙 _))) ≫
    (swapLeftIso S t₁₂₃ c₀₁₂).inv = _
  exact (Category.assoc _ _ _).trans (congrArg (fun x => _ ≫ (swapBend S a f _).map
    (comate P.toPlanarPivotal x) ≫ _) (Category.comp_id _))

/-- **The exchange keeps the trace of composites.** -/
theorem backTrace_swapNeg_swapPos (hS : S.IsSpherical)
    (β : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (α : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    S.backTrace (swapNeg S t₀₂₃ t₁₂₃ h c₀₁₂ c₀₁₃ β ≫ swapPos S t₀₂₃ t₁₂₃ h c₀₁₂ c₀₁₃ α) =
      S.backTrace (α ≫ β) := by
  let α' := α ≫ eqToHom (assocLeft_eq t₀₁₂ t₀₂₃)
  let β' := eqToHom (assocLeft_eq t₀₁₂ t₀₂₃).symm ≫ β
  calc
    _ = S.backTrace ((swapRightIso S t₀₂₃ c₀₁₃).hom ≫ (swapBend S a f (M.tensorObj e c)).map
          (comate P.toPlanarPivotal β' ≫ mate P.toPlanarPivotal α') ≫
        (swapRightIso S t₀₂₃ c₀₁₃).inv) := by
      rw [swapPos_apply, swapNeg_apply]
      simp [α', β']
      rfl
    _ = S.backTrace (mate P.toPlanarPivotal α' ≫ comate P.toPlanarPivotal β') := by
      rw [S.backTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        backTrace_swapBend S hS, S.backTrace_comp_comm]
    _ = S.backTrace (α' ≫ β') :=
      trace_mate_comp_comate P.toPlanarPivotal (fun γ => S.backTrace γ)
        (fun γ δ => S.backTrace_comp_comm γ δ) (fun γ => S.backTrace_rightTrace γ)
        (fun γ => S.backTrace_leftTrace γ) α' β'
    _ = S.backTrace (α ≫ β) := by simp [α', β']

end DouglasReutter.Reorder
