/-
Transposition along a dual object.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.RetractClasses
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TensorSpan

/-!
# Transposition along a dual object

In a symmetric monoidal complete 3-fold Segal space let `q` be a dual of `p` in the homotopy
category and `u` a unit object. Whiskering by `q` followed by composition with the evaluation
sends the arrows from `x` to `p` to the arrows from `q ⊗ x` to `u`, naturally in `x`; it is an
equivalence and keeps classes of retracts of identities.

* `HigherFusion.isIso_leftZigzag_transpose`, `HigherFusion.isIso_rightZigzag_transpose`: the two
  composites of the zigzags.
* `HigherFusion.exists_transposition`: the equivalences.
* `HigherFusion.exists_transposition_right`: the same with the dual as the second factor.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Zigzag

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {P Q : M} [ExactPairing P Q]

/-- The first zigzag, at an object isomorphic to the right one. -/
theorem isIso_coevaluation_evaluation {W : M} (ψ : W ⟶ P) [IsIso ψ] :
    IsIso (η_ P Q ▷ W ≫ (α_ P Q W).hom ≫ P ◁ (Q ◁ ψ ≫ ε_ P Q)) := by
  have h : η_ P Q ▷ W ≫ (α_ P Q W).hom ≫ P ◁ (Q ◁ ψ ≫ ε_ P Q) =
      𝟙_ M ◁ ψ ≫ (λ_ P).hom ≫ (ρ_ P).inv := by
    rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, ExactPairing.evaluation_coevaluation]
  rw [h]
  infer_instance

/-- The second zigzag, next to an object. -/
theorem isIso_evaluation_coevaluation (X : M) :
    IsIso (Q ◁ (η_ P Q ▷ X ≫ (α_ P Q X).hom) ≫ (α_ Q P (Q ⊗ X)).inv ≫ ε_ P Q ▷ (Q ⊗ X)) := by
  have h : Q ◁ (η_ P Q ▷ X ≫ (α_ P Q X).hom) ≫ (α_ Q P (Q ⊗ X)).inv ≫ ε_ P Q ▷ (Q ⊗ X) =
      (α_ Q (𝟙_ M) X).inv ≫ (Q ◁ η_ P Q ≫ (α_ Q P Q).inv ≫ ε_ P Q ▷ Q) ▷ X ≫
        (α_ (𝟙_ M) Q X).hom := by
    monoidal
  rw [h, ExactPairing.coevaluation_evaluation]
  infer_instance

/-- **First zigzag of a transposition**: the composite for the evaluation read at a triple. -/
theorem isIso_leftZigzag_transpose {U U' W F F' G' D Z' P' R : M} {Jσ : U' ⊗ W ⟶ W}
    {J₁ : Z' ⊗ W ⟶ R} {J₂ : F' ⊗ P' ⟶ R} {J₃ : F' ⊗ G' ⟶ Z'} {J₀ : G' ⊗ W ⟶ P'}
    {Jx : F ⊗ D ⟶ F} [IsIso Jσ] [IsIso J₂] [IsIso J₃] [IsIso J₀] [IsIso Jx]
    (ht : J₃ ▷ W ≫ J₁ = (α_ F' G' W).hom ≫ F' ◁ J₀ ≫ J₂) {e : U ⟶ U'} [IsIso e]
    {μ : U' ⟶ Z'} {υ : U ⟶ 𝟙_ M} [IsIso υ] {a : P ⟶ F} {k : F ⟶ F'} {k' : F' ⟶ F}
    {b : Q ⟶ G'} [IsIso b] [IsIso a] (hk : k ≫ k' = 𝟙 _)
    (hμ : e ≫ μ = υ ≫ η_ P Q ≫ ((a ≫ k) ⊗ₘ b) ≫ J₃) {ψ : W ⟶ P} [IsIso ψ] {δ : 𝟙_ M ⟶ D}
    [IsIso δ] :
    IsIso ((inv Jσ ≫ μ ▷ W ≫ J₁) ≫
      inv J₂ ≫ (k' ⊗ₘ (inv J₀ ≫ (inv b ⊗ₘ ψ) ≫ ε_ P Q ≫ δ)) ≫ Jx) := by
  have hμ' : μ = inv e ≫ υ ≫ η_ P Q ≫ ((a ≫ k) ⊗ₘ b) ≫ J₃ := by
    rw [← hμ, IsIso.inv_hom_id_assoc]
  have key : ((a ≫ k) ⊗ₘ b) ▷ W ≫ J₃ ▷ W ≫ J₁ ≫
        inv J₂ ≫ (k' ⊗ₘ (inv J₀ ≫ (inv b ⊗ₘ ψ) ≫ ε_ P Q ≫ δ)) =
      (α_ P Q W).hom ≫ P ◁ (Q ◁ ψ ≫ ε_ P Q) ≫ (a ⊗ₘ δ) := by
    have h₁ : b ▷ W ≫ J₀ ≫ inv J₀ ≫ (inv b ⊗ₘ ψ) ≫ ε_ P Q ≫ δ = (Q ◁ ψ ≫ ε_ P Q) ≫ δ := by
      rw [IsIso.hom_inv_id_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        IsIso.hom_inv_id, Category.id_comp, id_tensorHom, Category.assoc]
    rw [reassoc_of% ht, IsIso.hom_inv_id_assoc, ← tensorHom_id, associator_naturality_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, tensorHom_comp_tensorHom,
      Category.assoc, hk, Category.comp_id, tensorHom_id, h₁]
    rw [← id_tensorHom P, tensorHom_comp_tensorHom, Category.id_comp]
  have e₁ : (inv Jσ ≫ μ ▷ W ≫ J₁) ≫
      inv J₂ ≫ (k' ⊗ₘ (inv J₀ ≫ (inv b ⊗ₘ ψ) ≫ ε_ P Q ≫ δ)) ≫ Jx =
      inv Jσ ≫ (inv e ≫ υ) ▷ W ≫
        (η_ P Q ▷ W ≫ (α_ P Q W).hom ≫ P ◁ (Q ◁ ψ ≫ ε_ P Q)) ≫ (a ⊗ₘ δ) ≫ Jx := by
    simp only [hμ', comp_whiskerRight, Category.assoc, reassoc_of% key]
  have := isIso_coevaluation_evaluation (P := P) (Q := Q) ψ
  rw [e₁]
  infer_instance

/-- **Second zigzag of a transposition**: the composite for the evaluation read at a triple. -/
theorem isIso_rightZigzag_transpose {U Uc X F F' G G' Z R R' P₀ P₁ M₁ M₂ : M}
    {Jσ : U ⊗ X ⟶ X} {J₁ : Z ⊗ X ⟶ R} {J₂ : F ⊗ P₀ ⟶ R} {J₃ : F ⊗ G ⟶ Z} {J₀ : G ⊗ X ⟶ P₀}
    {K₀ : F' ⊗ P₁ ⟶ R'} {K₂ : G' ⊗ R' ⟶ M₂} {K₁ : M₁ ⊗ P₁ ⟶ M₂} {K₃ : G' ⊗ F' ⟶ M₁}
    {Jδ : Uc ⊗ P₁ ⟶ P₁} [IsIso Jσ] [IsIso J₀] [IsIso J₂] [IsIso K₀] [IsIso K₁] [IsIso K₃]
    [IsIso Jδ] (ht : J₃ ▷ X ≫ J₁ = (α_ F G X).hom ≫ F ◁ J₀ ≫ J₂)
    (hs : K₃ ▷ P₁ ≫ K₁ = (α_ G' F' P₁).hom ≫ G' ◁ K₀ ≫ K₂)
    {υ : U ⟶ 𝟙_ M} [IsIso υ] {a : P ⟶ F} {α' : F ⟶ F'} {b : Q ⟶ G} {κ : G ⟶ G'}
    {β : P₀ ⟶ P₁} [IsIso a] [IsIso α'] [IsIso b] [IsIso κ] [IsIso β] {δ : 𝟙_ M ⟶ Uc}
    [IsIso δ] :
    IsIso ((inv J₀ ≫ (κ ⊗ₘ ((inv Jσ ≫ (υ ≫ η_ P Q ≫ (a ⊗ₘ b) ≫ J₃) ▷ X ≫ J₁) ≫
        inv J₂ ≫ (α' ⊗ₘ β) ≫ K₀)) ≫ K₂) ≫
      inv K₁ ≫ ((inv K₃ ≫ (inv (b ≫ κ) ⊗ₘ inv (a ≫ α')) ≫ ε_ P Q ≫ δ) ▷ P₁) ≫ Jδ) := by
  obtain ⟨c, hc, rfl⟩ : ∃ c : Q ⟶ G', IsIso c ∧ κ = inv b ≫ c :=
    ⟨b ≫ κ, inferInstance, (IsIso.inv_hom_id_assoc b κ).symm⟩
  let B : Q ⊗ X ⟶ P₁ := b ▷ X ≫ J₀ ≫ β
  have hB : IsIso B := inferInstance
  have hL : (inv Jσ ≫ (υ ≫ η_ P Q ≫ (a ⊗ₘ b) ≫ J₃) ▷ X ≫ J₁) ≫ inv J₂ ≫ (α' ⊗ₘ β) ≫ K₀ =
      (inv Jσ ≫ υ ▷ X) ≫ (η_ P Q ▷ X ≫ (α_ P Q X).hom) ≫ ((a ≫ α') ⊗ₘ B) ≫ K₀ := by
    simp only [comp_whiskerRight, Category.assoc, reassoc_of% ht, IsIso.hom_inv_id_assoc]
    rw [← tensorHom_id (a ⊗ₘ b) X, associator_naturality_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_comp_tensorHom_assoc,
      Category.assoc, tensorHom_id]
  have hK : K₂ ≫ inv K₁ = G' ◁ inv K₀ ≫ (α_ G' F' P₁).inv ≫ K₃ ▷ P₁ := by
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, hs, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have e₁ : (inv J₀ ≫ ((inv b ≫ c) ⊗ₘ ((inv Jσ ≫ (υ ≫ η_ P Q ≫ (a ⊗ₘ b) ≫ J₃) ▷ X ≫ J₁) ≫
        inv J₂ ≫ (α' ⊗ₘ β) ≫ K₀)) ≫ K₂) ≫
      inv K₁ ≫ ((inv K₃ ≫ (inv (b ≫ inv b ≫ c) ⊗ₘ inv (a ≫ α')) ≫ ε_ P Q ≫ δ) ▷ P₁) ≫ Jδ =
      inv J₀ ≫ (inv b ⊗ₘ (inv Jσ ≫ υ ▷ X)) ≫
        (Q ◁ (η_ P Q ▷ X ≫ (α_ P Q X).hom) ≫ (α_ Q P (Q ⊗ X)).inv ≫ ε_ P Q ▷ (Q ⊗ X)) ≫
          (δ ⊗ₘ B) ≫ Jδ := by
    rw [hL]
    simp only [Category.assoc, reassoc_of% hK, comp_whiskerRight, hom_inv_whiskerRight'_assoc,
      IsIso.hom_inv_id_assoc, IsIso.inv_comp]
    have h₁ : ∀ {Y : M} (u : X ⟶ 𝟙_ M ⊗ X) (z : 𝟙_ M ⊗ X ⟶ P ⊗ (Q ⊗ X))
        (f : P ⊗ (Q ⊗ X) ⟶ F' ⊗ P₁) (r : G' ⊗ (F' ⊗ P₁) ⟶ Y),
        ((inv b ≫ c) ⊗ₘ (u ≫ z ≫ f ≫ K₀)) ≫ G' ◁ inv K₀ ≫ r =
          (inv b ⊗ₘ u) ≫ Q ◁ z ≫ (c ⊗ₘ f) ≫ r := by
      intro Y u z f r
      simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    have h₂ : ((c ⊗ₘ (a ≫ α')) ⊗ₘ B) ≫ (inv c ⊗ₘ inv α' ≫ inv a) ▷ P₁ ≫ ε_ P Q ▷ P₁ ≫ δ ▷ P₁ =
        ε_ P Q ▷ (Q ⊗ X) ≫ (δ ⊗ₘ B) := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
        Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp, id_tensorHom_id]
    have h := h₁ (inv Jσ ≫ υ ▷ X) (η_ P Q ▷ X ≫ (α_ P Q X).hom) ((a ≫ α') ⊗ₘ B)
      ((α_ G' F' P₁).inv ≫ (inv c ⊗ₘ inv α' ≫ inv a) ▷ P₁ ≫ ε_ P Q ▷ P₁ ≫ δ ▷ P₁ ≫ Jδ)
    simp only [Category.assoc] at h
    rw [h, associator_inv_naturality_assoc, reassoc_of% h₂]
  have := isIso_evaluation_coevaluation (P := P) (Q := Q) X
  rw [e₁]
  infer_instance

end Zigzag

section Tensor

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)

/-- The class of a composite, through the comparisons of its ends. -/
theorem homMk_tensorSpan_comp' {a a' b b' d d' : (C.obj (1 : ℕ)).Obj}
    (τ : (tensorSpan hC).Point a b d) (τ' : (tensorSpan hC).Point a' b' d')
    (k : hoCat ((C.obj (1 : ℕ)).homSpace a a')) (l : hoCat ((C.obj (1 : ℕ)).homSpace b b')) :
    letI := tensorCategory hC
    hoCat.homMk (((tensorSpan hC).comp τ τ').obj (k, l)).as =
      inv (pointHom hC τ) ≫ (hoCat.homMk k.as ⊗ₘ hoCat.homMk l.as) ≫ pointHom hC τ' :=
  (IsIso.eq_inv_comp _).2 (homMk_tensorSpan_comp hC τ τ' k l)

/-- The class of a composite with an identity last, through the comparisons of its ends. -/
theorem homMk_tensorSpan_whiskerRight {a a' b d d' : (C.obj (1 : ℕ)).Obj}
    (τ : (tensorSpan hC).Point a b d) (τ' : (tensorSpan hC).Point a' b d')
    (k : hoCat ((C.obj (1 : ℕ)).homSpace a a')) :
    letI := tensorCategory hC
    hoCat.homMk (((tensorSpan hC).comp τ τ').obj
        (k, hoCat.mk ((C.obj (1 : ℕ)).idHom b))).as =
      inv (pointHom hC τ) ≫ hoCat.homMk k.as ▷ hoCat.mk b ≫ pointHom hC τ' := by
  let _ := tensorCategory hC
  refine (homMk_tensorSpan_comp' hC τ τ' k _).trans ?_
  rw [← tensorHom_id]
  exact congrArg (fun t => inv (pointHom hC τ) ≫ (hoCat.homMk k.as ⊗ₘ t) ≫ pointHom hC τ')
    (hoCat.homMk_idHom b)

include hC in
/-- Every morphism is the class of an arrow. -/
theorem exists_hoCat_homMk_eq {a b : (C.obj (1 : ℕ)).Obj}
    (φ : (hoCat.mk a : hoCat (C.obj (1 : ℕ))) ⟶ hoCat.mk b) :
    ∃ k : hoCat ((C.obj (1 : ℕ)).homSpace a b), hoCat.homMk k.as = φ :=
  (hoCat.exists_homMk_eq (hC.2 (1 : ℕ)).1.isSegalSpace_zeroSlice φ).elim
    fun k hk => ⟨hoCat.mk k, hk⟩

/-- Every triple of objects is, up to isomorphism, that of an object over `⟨3⟩`. -/
theorem exists_triple (x y z : (C.obj (1 : ℕ)).Obj) :
    ∃ (t : (tensorAssoc hC).apex.Obj) (f g e ab be r : (C.obj (1 : ℕ)).Obj)
      (τ₃ : (tensorSpan hC).Point f g ab) (τ₂ : (tensorSpan hC).Point f be r)
      (τ₁ : (tensorSpan hC).Point ab e r) (τ₀ : (tensorSpan hC).Point g e be),
      objMap (tensorAssoc hC).face₃ t = τ₃.pt ∧ objMap (tensorAssoc hC).face₂ t = τ₂.pt ∧
        objMap (tensorAssoc hC).face₁ t = τ₁.pt ∧ objMap (tensorAssoc hC).face₀ t = τ₀.pt ∧
        Nonempty (hoCat.mk x ≅ hoCat.mk f) ∧ Nonempty (hoCat.mk y ≅ hoCat.mk g) ∧
        Nonempty (hoCat.mk z ≅ hoCat.mk e) := by
  let T := tensorAssoc hC
  let s := tensorSpan hC
  have := s.isPairSpan.isEquivalence
  have := T.isPairSpan.isEquivalence
  let M := Functor.prod' (hoCat.map s.first) (hoCat.map s.second)
  let o := (M.objPreimage (hoCat.mk y, hoCat.mk z)).as
  let io : M.obj (hoCat.mk o) ≅ (hoCat.mk y, hoCat.mk z) := M.objObjPreimageIso _
  let F := Functor.prod' (hoCat.map (T.face₃ ≫ s.first)) (hoCat.map T.face₀)
  let t := (F.objPreimage (hoCat.mk x, hoCat.mk o)).as
  let it : F.obj (hoCat.mk t) ≅ (hoCat.mk x, hoCat.mk o) := F.objObjPreimageIso _
  exact ⟨t, _, _, _, _, _, _, ⟨objMap T.face₃ t, rfl,
      (congrArg (fun h => objMap h t) T.second_eq).symm, rfl⟩,
    ⟨objMap T.face₂ t, (congrArg (fun h => objMap h t) T.first_eq).symm,
      (congrArg (fun h => objMap h t) T.right_eq).symm,
      (congrArg (fun h => objMap h t) T.total_eq).symm⟩,
    ⟨objMap T.face₁ t, (congrArg (fun h => objMap h t) T.left_eq).symm,
      (congrArg (fun h => objMap h t) T.last_eq).symm, rfl⟩,
    ⟨objMap T.face₀ t, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
    ⟨((CategoryTheory.Prod.fst _ _).mapIso it).symm⟩,
    ⟨((CategoryTheory.Prod.fst _ _).mapIso io).symm ≪≫
      ((hoCat.map s.first).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it)).symm⟩,
    ⟨((CategoryTheory.Prod.snd _ _).mapIso io).symm ≪≫
      ((hoCat.map s.second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it)).symm⟩⟩

/-- A unit object is the unit of the monoidal structure. -/
theorem nonempty_iso_unit_of_isUnitObj {u : (C.obj (1 : ℕ)).Obj} (hu : TensorCat.IsUnitObj C u) :
    letI := tensorCategory hC
    Nonempty (𝟙_ (hoCat (C.obj (1 : ℕ))) ≅ hoCat.mk u) := by
  obtain ⟨-, e, he⟩ := hu
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
  let hP := FusionFieldTheory.segalDiagram_hoDiagram hC
  have hz : gammaFromZero = SegalGamma.unitHom (1 : ℕ) := SegalGamma.hom_zero_ext _ _
  exact ⟨(gammaPr (hoDiagram C) gammaFromZero).mapIso (hP.zeroIso _ (hoCat.mk e)) ≪≫
    eqToIso (congrArg (fun f => hoCat.mk (objMap (C.map f) e)) hz) ≪≫ i⟩

/-- Compositions with arrows of one class last are isomorphic. -/
theorem nonempty_compRight_congr {a b c : (C.obj (1 : ℕ)).Obj}
    {j j' : hoCat ((C.obj (1 : ℕ)).homSpace b c)}
    (e : hoCat.homMk j.as = hoCat.homMk j'.as) :
    Nonempty (compRight (hC.2 (1 : ℕ)) a j ≅ compRight (hC.2 (1 : ℕ)) a j') := by
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq (hC.2 (1 : ℕ)) (a := j.as) (a' := j'.as) e
  exact ⟨Functor.isoWhiskerRight (NatIso.ofComponents (fun p => (Iso.refl p).prod i) fun f =>
    Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)) _⟩

variable {p q u : (C.obj (1 : ℕ)).Obj}
  (hpq : @ExactPairing _ _ (tensorCategory hC) (hoCat.mk p) (hoCat.mk q))

include hpq in
/-- **Whiskering back along a dual is an equivalence** near every pair with first the dual. -/
theorem isEquivalence_whiskerFst_evaluation
    (i : letI := tensorCategory hC; 𝟙_ (hoCat (C.obj (1 : ℕ))) ≅ hoCat.mk u)
    {x z : (C.obj (1 : ℕ)).Obj} (τ : (tensorSpan hC).Point q x z)
    {t' : (tensorAssoc hC).apex.Obj} {f' g' w' n' z' r' : (C.obj (1 : ℕ)).Obj}
    {τ₃' : (tensorSpan hC).Point f' g' n'} {τ₂' : (tensorSpan hC).Point f' z' r'}
    {τ₁' : (tensorSpan hC).Point n' w' r'} {τ₀' : (tensorSpan hC).Point g' w' z'}
    (k₃' : objMap (tensorAssoc hC).face₃ t' = τ₃'.pt)
    (k₂' : objMap (tensorAssoc hC).face₂ t' = τ₂'.pt)
    (k₁' : objMap (tensorAssoc hC).face₁ t' = τ₁'.pt)
    (k₀' : objMap (tensorAssoc hC).face₀ t' = τ₀'.pt) (a' : hoCat.mk p ≅ hoCat.mk f')
    (b' : hoCat.mk q ≅ hoCat.mk g') (ψ : hoCat.mk w' ≅ hoCat.mk p)
    {l : hoCat ((C.obj (1 : ℕ)).homSpace q g')} (hl : hoCat.homMk l.as = b'.hom)
    {ε : hoCat ((C.obj (1 : ℕ)).homSpace z' u)}
    (hε : letI := tensorCategory hC
      hoCat.homMk ε.as = inv (pointHom hC τ₀') ≫ (b'.inv ⊗ₘ ψ.hom) ≫
        hpq.evaluation' ≫ i.hom) :
    ((tensorSpan hC).whiskerFst τ τ₀' l ⋙ compRight (hC.2 (1 : ℕ)) z ε).IsEquivalence := by
  let _ := tensorCategory hC
  let _ := hpq
  have hA := hC.2 (1 : ℕ)
  obtain ⟨t, f₁, g, f₂, n, z₀, r, τ₃, τ₂, τ₁, τ₀, k₃, k₂, k₁, k₀, ⟨a⟩, ⟨b⟩, ⟨φ⟩⟩ :=
    exists_triple hC p q x
  let d := unitUnder (C := C) f₁
  let υ := unitUnderIso hC f₂
  let δ := unitUnderIso hC f₁
  obtain ⟨η, hη⟩ := exists_hoCat_homMk_eq hC
    (υ.hom ≫ η_ (hoCat.mk p) (hoCat.mk q) ≫ (a.hom ⊗ₘ b.hom) ≫ pointHom hC τ₃)
  -- transposition at the triple is an equivalence
  have : IsIso (hoCat.homMk (hoCat.mk ((C.obj (1 : ℕ)).idHom f₁)).as) :=
    (hoCat.homMk_idHom f₁).symm ▸ (inferInstance : IsIso (𝟙 (hoCat.mk f₁)))
  have hT : (transposeArrow hA (tensorLeftUnit hC f₂) τ₁ τ₂ (tensorRightUnit hC f₁)
      η (hoCat.mk ((C.obj (1 : ℕ)).idHom f₁))).IsEquivalence := by
    refine isEquivalence_transposeArrow hA hA (tensorAssoc hC) t τ₃ τ₂ τ₁ τ₀ k₃ k₂ k₁ k₀
      (tensorLeftUnit hC) (exists_whiskerFst_tensorLeftUnit hC) (tensorRightUnit hC f₁)
      η (hoCat.mk ((C.obj (1 : ℕ)).idHom f₁)) (tensorAssoc hC) (tensorLeftUnit hC)
          (exists_whiskerFst_tensorLeftUnit hC)
      ?_ ?_
    · intro t₂ f₁'' w'' r'' g'' n'' p'' σ₃ σ₂ σ₁ σ₀ j₃ j₂ j₁ j₀ k k' l' ω e μ hk hkk hl' hω he hμ
      obtain ⟨e₀, he₀⟩ := exists_hoCat_homMk_eq hC
        (inv (pointHom hC σ₀) ≫ (inv (b.hom ≫ hoCat.homMk l'.as) ⊗ₘ
          (inv (hoCat.homMk ω.as) ≫ a.inv)) ≫ ε_ (hoCat.mk p) (hoCat.mk q) ≫ δ.inv)
      refine ⟨e₀, ?_⟩
      rw [homMk_compFunctor_obj, homMk_tensorSpan_whiskerRight, homMk_tensorSpan_comp', he₀]
      refine isIso_leftZigzag_transpose (pointHom_assoc hC t₂ σ₃ σ₂ σ₁ σ₀ j₃ j₂ j₁ j₀)
        (a := a.hom) (b := b.hom ≫ hoCat.homMk l'.as) (υ := υ.hom) (e := hoCat.homMk e.as)
        (ψ := inv (hoCat.homMk ω.as) ≫ a.inv) (δ := δ.inv) (hkk.trans (hoCat.homMk_idHom _)) ?_
      refine hμ.trans ?_
      rw [homMk_tensorSpan_comp', hη]
      simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]
    · intro s f'' r'' g'' p'' m m₁ ζ₃ ζ₂ ζ₁ ζ₀ j₃ j₂ j₁ j₀ κ α β hκ hα hβ
      obtain ⟨e₀, he₀⟩ := exists_hoCat_homMk_eq hC
        (inv (pointHom hC ζ₃) ≫ (inv (b.hom ≫ hoCat.homMk κ.as) ⊗ₘ
          inv (a.hom ≫ hoCat.homMk α.as)) ≫ ε_ (hoCat.mk p) (hoCat.mk q) ≫
            (unitUnderIso hC p'').inv)
      refine ⟨e₀, ?_⟩
      rw [homMk_compFunctor_obj, homMk_tensorSpan_whiskerRight, homMk_tensorSpan_comp',
        homMk_compFunctor_obj, homMk_tensorSpan_whiskerRight, homMk_tensorSpan_comp', he₀, hη]
      exact isIso_rightZigzag_transpose (pointHom_assoc hC t τ₃ τ₂ τ₁ τ₀ k₃ k₂ k₁ k₀)
        (pointHom_assoc hC s ζ₃ ζ₂ ζ₁ ζ₀ j₃ j₂ j₁ j₀)
  -- whiskering back at the triple
  obtain ⟨k, hk⟩ := exists_hoCat_homMk_eq hC (a.inv ≫ a'.hom)
  obtain ⟨k', hk'⟩ := exists_hoCat_homMk_eq hC (a'.inv ≫ a.hom)
  obtain ⟨lt, hlt⟩ := exists_hoCat_homMk_eq hC (b.inv ≫ b'.hom)
  have hkk : hoCat.homMk k.as ≫ hoCat.homMk k'.as = 𝟙 _ := by simp [hk, hk']
  obtain ⟨e, he, hes⟩ := exists_whiskerFst_tensorLeftUnit hC f₂ w'
  let m := ((tensorSpan hC).comp τ₃ τ₃').obj (k, lt)
  obtain ⟨μ, hμ⟩ := exists_hoCat_homMk_eq hC
    (inv (hoCat.homMk e.as) ≫ hoCat.homMk η.as ≫ hoCat.homMk m.as)
  have hμ' : hoCat.homMk e.as ≫ hoCat.homMk μ.as = hoCat.homMk η.as ≫ hoCat.homMk m.as := by
    rw [hμ, IsIso.hom_inv_id_assoc]
  obtain ⟨j, hj⟩ := exists_hoCat_homMk_eq hC (δ.hom ≫ i.hom)
  obtain ⟨e₀, he₀⟩ := exists_hoCat_homMk_eq hC
    (inv (pointHom hC τ₀') ≫ (inv b'.hom ⊗ₘ ψ.hom) ≫ ε_ (hoCat.mk p) (hoCat.mk q) ≫ δ.inv)
  have hX : IsIso (hoCat.homMk ((compFunctor hA w' r' f₁).obj
      (((tensorSpan hC).comp (tensorLeftUnit hC w') τ₁').obj
          (μ, hoCat.mk ((C.obj (1 : ℕ)).idHom w')),
        ((tensorSpan hC).comp τ₂' (tensorRightUnit hC f₁)).obj
          (k', e₀))).as) := by
    rw [homMk_compFunctor_obj, homMk_tensorSpan_whiskerRight, homMk_tensorSpan_comp', he₀]
    refine isIso_leftZigzag_transpose (pointHom_assoc hC t' τ₃' τ₂' τ₁' τ₀' k₃' k₂' k₁' k₀')
      (a := a.hom) (b := b'.hom) (υ := υ.hom) (e := hoCat.homMk e.as) (ψ := ψ.hom)
      (δ := δ.inv) hkk ?_
    refine hμ'.trans ?_
    rw [homMk_tensorSpan_comp', hη, hk, hlt]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id_assoc]
  obtain ⟨ek⟩ := nonempty_iso_of_homMk_eq hA
    (a := ((compFunctor hA f₁ f' f₁).obj (k, k')).as)
    (a' := (C.obj (1 : ℕ)).idHom f₁)
    ((homMk_compFunctor_obj hA k k').trans
      (hkk.trans (hoCat.homMk_idHom f₁).symm))
  obtain ⟨eμ⟩ := nonempty_iso_of_homMk_eq hA
    ((homMk_compFunctor_obj hA e μ).trans
      (hμ'.trans (homMk_compFunctor_obj hA η m).symm))
  obtain ⟨c₁⟩ := nonempty_transposeArrow_whisker hA hA (tensorAssoc hC) t t' τ₃ τ₂ τ₁ τ₀ τ₃' τ₂'
    τ₁' τ₀' k₃ k₂ k₁ k₀ k₃' k₂' k₁' k₀' (tensorLeftUnit hC f₂) (tensorLeftUnit hC w') hes
    (tensorRightUnit hC f₁) η μ lt ek eμ e₀
  have hc := @Functor.isEquivalence_of_iso _ _ _ _ _ _ c₁.symm
    (@isEquivalence_compRight _ _ hA _ _ _ _ hX)
  have hW := @Functor.isEquivalence_of_comp_right _ _ _ _ _ _
    ((tensorSpan hC).whiskerFst τ₀ τ₀' lt ⋙ compRight hA z₀ e₀) _ hT hc
  -- change of the target and of the pair
  have hj' : IsIso (hoCat.homMk j.as) := hj ▸ inferInstance
  obtain ⟨cj⟩ := nonempty_compRight_comp hA (a := z₀) e₀ j
  obtain ⟨cε⟩ := nonempty_compRight_congr hC (a := z₀) (j' := ε)
    ((homMk_compFunctor_obj hA e₀ j).trans (by
      rw [he₀, hj, hε, IsIso.Iso.inv_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rfl))
  let R := compRight hA z₀ j
  have hR : R.IsEquivalence := isEquivalence_compRight hA j.as
  have hW' : ((tensorSpan hC).whiskerFst τ₀ τ₀' lt ⋙
      compRight hA z₀ ε).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (cj ≪≫ cε))
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ R hW hR)
  obtain ⟨κ, hκ⟩ := exists_hoCat_homMk_eq hC b.hom
  obtain ⟨ξ, hξ⟩ := exists_hoCat_homMk_eq hC φ.hom
  obtain ⟨ei⟩ := nonempty_iso_of_homMk_eq hA
    (a := ((compFunctor hA q g g').obj (κ, lt)).as) (a' := l.as)
    ((homMk_compFunctor_obj hA κ lt).trans (by rw [hκ, hlt, hl]; simp))
  obtain ⟨cl⟩ := CompSpan.nonempty_whiskerFst_compLeft (tensorSpan hC) hA τ τ₀ τ₀' ei
    ξ
  let Φ := ((tensorSpan hC).comp τ τ₀).obj (κ, ξ)
  obtain ⟨cc⟩ := nonempty_compLeft_compRight hA Φ ε
  have hΦ : IsIso (hoCat.homMk Φ.as) :=
    CompSpan.isIso_homMk_comp (tensorSpan hC) τ τ₀ (hκ ▸ inferInstance) (hξ ▸ inferInstance)
  have hΦ' : (compLeft hA u Φ).IsEquivalence := @isEquivalence_compLeft _ _ hA _ _ _ Φ.as hΦ
  have hξ' : IsIso (hoCat.homMk ξ.as) := hξ ▸ inferInstance
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
    (compLeft hA w' ξ) _ (@isEquivalence_compLeft _ _ hA _ _ _ ξ.as hξ')
    (@Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ cc.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cl _ ≪≫
          Functor.associator _ _ _)
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hW' hΦ'))

include hpq in
/-- **Transposition along a dual**: the arrows to `p` are equivalent to those from the products
with its dual `q` to the unit, compatibly with composition. -/
theorem exists_transposition (hu : TensorCat.IsUnitObj C u) :
    ∃ Q : ∀ {x z : (C.obj (1 : ℕ)).Obj}, (tensorSpan hC).Point q x z →
        (hoCat ((C.obj (1 : ℕ)).homSpace x p) ⥤ hoCat ((C.obj (1 : ℕ)).homSpace z u)),
      (∀ {x z} (τ : (tensorSpan hC).Point q x z),
        (Q τ).IsEquivalence ∧ KeepsIdRetracts (Q τ)) ∧
      ∀ {x x' z z'} (τ : (tensorSpan hC).Point q x z) (τ' : (tensorSpan hC).Point q x' z')
        (f : hoCat ((C.obj (1 : ℕ)).homSpace x' x)),
        Nonempty (compLeft (hC.2 (1 : ℕ)) p f ⋙ Q τ' ≅
          Q τ ⋙ compLeft (hC.2 (1 : ℕ)) u
            (((tensorSpan hC).comp τ' τ).obj (hoCat.mk ((C.obj (1 : ℕ)).idHom q), f))) := by
  let _ := tensorCategory hC
  let _ := hpq
  have hA := hC.2 (1 : ℕ)
  obtain ⟨i⟩ := nonempty_iso_unit_of_isUnitObj hC hu
  obtain ⟨t', f', g', w', n', z', r', τ₃', τ₂', τ₁', τ₀', k₃', k₂', k₁', k₀', ⟨a'⟩, ⟨b'⟩, ⟨c'⟩⟩ :=
    exists_triple hC p q p
  obtain ⟨ω, hω⟩ := exists_hoCat_homMk_eq hC c'.hom
  obtain ⟨l, hl⟩ := exists_hoCat_homMk_eq hC b'.hom
  obtain ⟨ε, hε⟩ := exists_hoCat_homMk_eq hC
    (inv (pointHom hC τ₀') ≫ (b'.inv ⊗ₘ c'.inv) ≫ ε_ (hoCat.mk p) (hoCat.mk q) ≫ i.hom)
  have hω' : IsIso (hoCat.homMk ω.as) := hω ▸ inferInstance
  refine ⟨fun {x z} τ => compRight hA x ω ⋙
    (tensorSpan hC).whiskerFst τ τ₀' l ⋙ compRight hA z ε, fun {x z} τ => ?_,
    fun {x x' z z'} τ τ' f => ?_⟩
  · exact ⟨@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (isEquivalence_compRight hA ω.as)
      (isEquivalence_whiskerFst_evaluation hC hpq i τ k₃' k₂' k₁' k₀' a' b' c'.symm hl hε),
      (keepsIdRetracts_compRight hA x ω).comp
        ((keepsIdRetracts_whiskerFst _ τ τ₀' l).comp (keepsIdRetracts_compRight hA z ε))⟩
  · let Φ := ((tensorSpan hC).comp τ' τ).obj (hoCat.mk ((C.obj (1 : ℕ)).idHom q), f)
    obtain ⟨e₁⟩ := nonempty_compLeft_compRight hA f ω
    obtain ⟨e₂⟩ := CompSpan.nonempty_whiskerFst_compLeft (tensorSpan hC) hA τ' τ τ₀'
      ((nonempty_compFunctor_leftUnit (tensorSpan hC).isPairSpan.fst_complete).some.app
        l) f
    obtain ⟨e₃⟩ := nonempty_compLeft_compRight hA Φ ε
    exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e₂.symm _ ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ e₃ ≪≫ (Functor.associator _ _ _).symm) ≪≫
      (Functor.associator _ _ _).symm⟩

include hpq in
/-- Transposition along a dual with the dual last: the arrows to `p` are equivalent to those from
the products `x ⊗ q` to the unit, compatibly with composition. -/
theorem exists_transposition_right (hu : TensorCat.IsUnitObj C u) :
    ∃ Q : ∀ {x z : (C.obj (1 : ℕ)).Obj}, (tensorSpan hC).Point x q z →
        (hoCat ((C.obj (1 : ℕ)).homSpace x p) ⥤ hoCat ((C.obj (1 : ℕ)).homSpace z u)),
      (∀ {x z} (τ : (tensorSpan hC).Point x q z),
        (Q τ).IsEquivalence ∧ KeepsIdRetracts (Q τ)) ∧
      ∀ {x x' z z'} (τ : (tensorSpan hC).Point x q z) (τ' : (tensorSpan hC).Point x' q z')
        (f : hoCat ((C.obj (1 : ℕ)).homSpace x' x)),
        Nonempty (compLeft (hC.2 (1 : ℕ)) p f ⋙ Q τ' ≅
          Q τ ⋙ compLeft (hC.2 (1 : ℕ)) u
            (((tensorSpan hC).comp τ' τ).obj (f, hoCat.mk ((C.obj (1 : ℕ)).idHom q)))) := by
  obtain ⟨Q, hQ, hn⟩ := exists_transposition hC hpq hu
  refine ⟨fun τ => Q (exchangePoint hC τ), fun τ => hQ _, fun {x x' z z'} τ τ' f => ?_⟩
  obtain ⟨i⟩ := hn (exchangePoint hC τ) (exchangePoint hC τ') f
  obtain ⟨e⟩ := nonempty_iso_of_homMk_eq (hC.2 (1 : ℕ))
    (homMk_comp_exchangePoint hC τ' τ f (hoCat.mk ((C.obj (1 : ℕ)).idHom q)))
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (NatIso.ofComponents
    (fun k => e.prod (Iso.refl k)) fun g => Prod.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id g).trans (Category.id_comp g).symm)) _)⟩

end Tensor

end HigherFusion

end
