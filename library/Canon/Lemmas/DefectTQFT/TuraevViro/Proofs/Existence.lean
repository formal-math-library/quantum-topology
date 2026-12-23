/-
The Turaev–Viro theory over every field.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.ClosedTheory
import Canon.DefectTQFT.Orbifold.Proofs.Family.IsSum
import Canon.DefectTQFT.TuraevViro
import Canon.Lemmas.Bordism.CollarReparam
import Canon.Lemmas.DefectTQFT.MatrixResolution
import Canon.Lemmas.DefectTQFT.TuraevViro.Proofs.Coherence
import Canon.Lemmas.DefectTQFT.TuraevViro.Proofs.Operations
import Canon.Lemmas.FurtherTheory.TuraevViro.SumColourings

/-!
# The Turaev–Viro theory over every field

Every finite semisimple spherical category of non-zero dimension, over any field, has a Turaev–Viro
theory: its spaces are the images of the state sums of cylinders.

## Main definitions

* `DefectTQFT.turaevViroResolution`: the colourings of triangulated surfaces and the state sums.

## Main results

* `DefectTQFT.exists_isTuraevViroTQFT`: there is a Turaev–Viro theory.
-/

open CategoryTheory MonoidalCategory FurtherTheory

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} (S : Fin N → {Y : C // IsSimpleObject k Y}) {X Y : BordismB.ClosedOrientedManifold 2}

section Colourings

variable {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

variable (τ₁ τ₂) in
/-- The colourings of a disjoint union are the pairs of colourings of its parts. -/
def splitColouring : (τ₁.sum τ₂).Colouring k S ≃ τ₁.Colouring k S × τ₂.Colouring k S :=
  Equiv.ofBijective _ (bijective_restrictEnd k S OrderedTriangulation.isSum_sum)

/-- The first of the two is the restriction to the first part. -/
theorem restricts_splitColouring_fst (c : (τ₁.sum τ₂).Colouring k S) :
    Restricts inlV c (splitColouring S τ₁ τ₂ c).1 :=
  (restricts_iff_restrictEnd_eq _ _ _).2 rfl

/-- The second is the restriction to the second part. -/
theorem restricts_splitColouring_snd (c : (τ₁.sum τ₂).Colouring k S) :
    Restricts inrV c (splitColouring S τ₁ τ₂ c).2 :=
  (restricts_iff_restrictEnd_eq _ _ _).2 rfl

/-- The empty surface has one colouring. -/
@[implicit_reducible]
def uniqueColouring [IsEmpty X.carrier] (τ : OrderedTriangulation X) : Unique (τ.Colouring k S) :=
  have h : IsEmpty (Fin τ.toTriangulation.numVertices) := isEmpty_fin_numVertices _
  { default := ⟨fun e => h.elim e.1.1, fun t => h.elim t.1.1⟩
    uniq := fun _ => Sigma.ext (funext fun e => h.elim e.1.1)
      (Function.hfunext rfl fun t => h.elim t.1.1) }

end Colourings

/-- The state sum of a class of bordisms between triangulated surfaces. -/
def classStateSum (f : X ⟶ Y) (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y) :
    Matrix (τ₂.Colouring k S) (τ₁.Colouring k S) k :=
  (exists_bordismTriangulation (BordismB.Hom.exists_rep f).choose τ₁ τ₂).choose.stateSum S

variable (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
include hdim

/-- It is the state sum of every triangulation of every bordism of the class. -/
theorem classStateSum_eq {W : BordismB X Y} {f : X ⟶ Y} (hW : BordismB.Hom.mk W = f)
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂) :
    classStateSum S f τ₁ τ₂ = t.stateSum S :=
  BordismTriangulation.stateSum_eq_of_mk_eq _
    ((BordismB.Hom.exists_rep f).choose_spec.trans hW.symm) hdim t

variable (hC : IsFiniteSemisimpleSpherical k C)
  (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
include hC hS

/-- The state sum of the identity of a disjoint union, between two triangulations made of the
same two. -/
theorem classStateSum_id_of_isSum {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    {τ : OrderedTriangulation (X ⊗ Y)}
    {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
    {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
    (h : τ.IsSum τ₁ τ₂ f₁ f₂) {a : τ₁.Colouring k S} {b : τ₂.Colouring k S} {c : τ.Colouring k S}
    (ha : Restricts f₁ c a) (hb : Restricts f₂ c b) (d : (τ₁.sum τ₂).Colouring k S) :
    classStateSum S (𝟙 (X ⊗ Y)) (τ₁.sum τ₂) τ c d =
      classStateSum S (𝟙 X) τ₁ τ₁ a (splitColouring S τ₁ τ₂ d).1 *
        classStateSum S (𝟙 Y) τ₂ τ₂ b (splitColouring S τ₁ τ₂ d).2 := by
  let E := h.endIso.symm id fun _ => rfl
  have h₁ x : E.e (f₁ x) = inlV x := (Equiv.symm_apply_eq _).2 (h.equiv_inlV x).symm
  have h₂ x : E.e (f₂ x) = inrV x := (Equiv.symm_apply_eq _).2 (h.equiv_inrV x).symm
  have hE : ∀ a b, a < b → {a, b} ∈ τ.toTriangulation.faces → E.e a < E.e b := fun x y hxy hm => by
    rcases h.exists_of_mem hm with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    all_goals
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_self x {y})
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self y))
    · rw [h₁, h₁]
      exact strictMono_inlV (h.strictMono_left.lt_iff_lt.1 hxy)
    · rw [h₂, h₂]
      exact strictMono_inrV (h.strictMono_right.lt_iff_lt.1 hxy)
  have hEnd := isEnd_of_isOrdEmbedding (E.ordIso hE).toIsOrdEmbedding
  obtain ⟨e, he⟩ := (E.ordIso hE).bijective_restrictEnd.surjective c
  have he : Restricts E.e e c := (restricts_iff_restrictEnd_eq hEnd _ _).2 he
  obtain ⟨t, -⟩ := exists_bordismTriangulation (BordismB.cylinder (X.sum Y)) (τ₁.sum τ₂) τ
  obtain ⟨s, -⟩ := exists_bordismTriangulation (BordismB.cylinder (X.sum Y)) (τ₁.sum τ₂)
    (τ₁.sum τ₂)
  refine (congrFun (congrFun (classStateSum_eq S hdim rfl t) _) _).trans ((stateSum_relabelOut hdim
    (Diffeomorph.refl _ _ _) (BordismB.preserves_refl _) rfl E (fun _ => rfl) hE s t he).trans ?_)
  exact stateSum_cylinder_sum hC hdim hS _ _ s (BordismB.Hom.exists_rep _).choose_spec
    (BordismB.Hom.exists_rep _).choose_spec rfl
    (he.comp hEnd (isSubtriangulation_inl h).isEnd ha h₁)
    (he.comp hEnd (isSubtriangulation_inr h).isEnd hb h₂)
    (restricts_splitColouring_fst S d) (restricts_splitColouring_snd S d)

/-- The colourings of triangulated surfaces and the state sums of classes of bordisms. -/
def turaevViroResolution : MatrixResolution (BordismB.ClosedOrientedManifold 2) k where
  State := OrderedTriangulation
  nonempty := nonempty_orderedTriangulation
  Colour τ := τ.Colouring k S
  value := classStateSum S
  value_comp f g t u v := BordismTriangulation.stateSum_of_comp_eq_mk hC hdim hS (by
    rw [(BordismB.Hom.exists_rep f).choose_spec, (BordismB.Hom.exists_rep g).choose_spec,
      (BordismB.Hom.exists_rep (f ≫ g)).choose_spec]) _ _ _
  unit := (nonempty_orderedTriangulation _).some
  unique := by
    have : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold 2)).carrier :=
      inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
    exact uniqueColouring S _
  value_unit := by
    have : IsEmpty (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty 2)).carrier :=
      (BordismB.cylinderDiffeomorph (BordismB.ClosedOrientedManifold.empty 2)).toEquiv.isEmpty
    obtain ⟨t, -⟩ := exists_bordismTriangulation
      (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty 2))
      (nonempty_orderedTriangulation _).some (nonempty_orderedTriangulation _).some
    exact (congrFun (congrFun (classStateSum_eq S hdim rfl t) _) _).trans
      (stateSum_eq_one hC hS t _ _)
  tensor := OrderedTriangulation.sum
  split := splitColouring S
  value_tensor f g t u t' u' c' c :=
    BordismTriangulation.stateSum_of_tensorHom_eq_mk hC hdim hS (by
        rw [(BordismB.Hom.exists_rep f).choose_spec, (BordismB.Hom.exists_rep g).choose_spec,
          (BordismB.Hom.exists_rep (f ⊗ₘ g)).choose_spec]) _ _ _
      (restricts_splitColouring_fst S c) (restricts_splitColouring_snd S c)
      (restricts_splitColouring_fst S c') (restricts_splitColouring_snd S c')
  value_associator t u v c' c := (stateSum_associator hC hdim hS
      (BordismB.Hom.exists_rep _).choose_spec _ (BordismB.Hom.exists_rep _).choose_spec _
      (BordismB.Hom.exists_rep _).choose_spec _ (BordismB.Hom.exists_rep _).choose_spec _
      (restricts_splitColouring_fst S c') (restricts_splitColouring_snd S c')
      (restricts_splitColouring_fst S _) (restricts_splitColouring_snd S _)
      (restricts_splitColouring_fst S c) (restricts_splitColouring_snd S c)
      (restricts_splitColouring_fst S _) (restricts_splitColouring_snd S _)).trans (mul_assoc _ _ _)
  value_leftUnitor t c' c := stateSum_leftUnitor hC hdim hS
    (BordismB.Hom.exists_rep _).choose_spec _ (BordismB.Hom.exists_rep _).choose_spec _
    (restricts_splitColouring_snd S c)
  value_rightUnitor t c' c := stateSum_rightUnitor hC hdim hS
    (BordismB.Hom.exists_rep _).choose_spec _ (BordismB.Hom.exists_rep _).choose_spec _
    (restricts_splitColouring_fst S c)
  value_braiding t u c' c := (stateSum_braiding hC hdim hS
    (BordismB.Hom.exists_rep _).choose_spec _ (BordismB.Hom.exists_rep _).choose_spec _
    (BordismB.Hom.exists_rep _).choose_spec _
    (restricts_splitColouring_fst S c') (restricts_splitColouring_snd S c')
    (restricts_splitColouring_fst S c) (restricts_splitColouring_snd S c)).trans (mul_comm _ _)

/-- **The Turaev–Viro theory exists**, for every finite semisimple spherical category of non-zero
dimension, over any field. -/
theorem exists_isTuraevViroTQFT :
    ∃ T : BordismB.TQFT 2 (ModuleCat.{u} k), IsTuraevViroTQFT S T := by
  let R := turaevViroResolution S hdim hC hS
  have hR : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {f : X ⟶ Y},
      BordismB.Hom.mk W = f → ∀ {t : OrderedTriangulation X} {u : OrderedTriangulation Y}
      (a : BordismTriangulation W t u),
      (R.resolution.map f t u).hom = (Matrix.mulVecLin (a.stateSum S) :
        (t.Colouring k S → k) →ₗ[k] (u.Colouring k S → k)) := fun hW t u a =>
    congrArg (fun M : Matrix (u.Colouring k S) (t.Colouring k S) k => M.mulVecLin)
      (classStateSum_eq S hdim hW a)
  refine ⟨BordismB.TQFT.ofBraided R.resolution.toFunctor R.braided, hC, hdim, hS,
    fun τ => (R.resolution.inclusion τ).hom,
    fun X τ => (R.resolution.injective_range_inclusion τ).1, fun X τ W t hW => ?_,
    fun X Y W τ₁ τ₂ t y => ?_, fun τ c => ?_, fun X Y τ₁ τ₂ τ f₁ f₂ h a b c ha hb y z =>
      R.inclusion_tensorIso (classStateSum_id_of_isSum S hdim hC hS h ha hb) y z⟩
  · rw [← hR hW t]
    exact (R.resolution.injective_range_inclusion τ).2
  · exact (congrArg (fun g => g.hom y)
      (R.resolution.map_inclusion (BordismB.Hom.mk W) τ₁ τ₂)).trans
        (congrFun (congrArg DFunLike.coe (hR rfl t)) _)
  · have : IsEmpty (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty 2)).carrier :=
      (BordismB.cylinderDiffeomorph (BordismB.ClosedOrientedManifold.empty 2)).toEquiv.isEmpty
    obtain ⟨t, -⟩ := exists_bordismTriangulation
      (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty 2)) R.unit τ
    exact (R.inclusion_unitIso τ c).trans ((congrFun (congrFun (classStateSum_eq S hdim rfl t) _)
      _).trans (stateSum_eq_one hC hS t _ _))

end DefectTQFT

end
