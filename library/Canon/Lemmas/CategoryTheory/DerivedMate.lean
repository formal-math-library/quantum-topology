import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Transposes of natural families and their lifts to derived functors

Let `L ⊣ R` be an adjunction, `T` and `T'` endofunctors of its two categories and
`π : T R ⟶ R T'` a natural family.  The transposes `L T ⟶ T' L` of `π` form a natural
transformation.  If this transformation lifts to functors computed by `T`, `T'`, `L` and `R` on
other categories, then the mate of the lift is invertible where `π` is, at objects at which those
functors are computed by `T'` and `R`.

## Main definitions and results

* `CategoryTheory.Adjunction.transposeTrans`: the transposes of a natural family.
* `CategoryTheory.IsDerivedLiftAt`, `CategoryTheory.isDerivedLiftAt_of_zigzag`: lifts spread
  along zigzags.
* `CategoryTheory.isIso_unit_comp_lift_comp_counit_of_iso`: the mate of a lift is invertible.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

noncomputable section

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {L : A ⥤ B} {R : B ⥤ A}
  (adj : L ⊣ R) {T : A ⥤ A} {T' : B ⥤ B}

/-- The transposes of a natural family `T (R b) ⟶ R (T' b)` are natural. -/
theorem Adjunction.transpose_naturality (π : ∀ b, T.obj (R.obj b) ⟶ R.obj (T'.obj b))
    (hπ : ∀ {b b'} (φ : b ⟶ b'), T.map (R.map φ) ≫ π b' = π b ≫ R.map (T'.map φ))
    {a a' : A} (φ : a ⟶ a') :
    L.map (T.map φ) ≫ (adj.homEquiv _ _).symm (T.map (adj.unit.app a') ≫ π (L.obj a')) =
      (adj.homEquiv _ _).symm (T.map (adj.unit.app a) ≫ π (L.obj a)) ≫ T'.map (L.map φ) := by
  rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
  refine congrArg _ ?_
  rw [← T.map_comp_assoc, ← adj.unit_naturality, T.map_comp_assoc, hπ, Category.assoc]

/-- The transpose of a natural family followed by the counit gives the family back. -/
theorem Adjunction.unit_comp_transpose_comp_counit (π : ∀ b, T.obj (R.obj b) ⟶ R.obj (T'.obj b))
    (hπ : ∀ {b b'} (φ : b ⟶ b'), T.map (R.map φ) ≫ π b' = π b ≫ R.map (T'.map φ)) (b : B) :
    adj.unit.app (T.obj (R.obj b)) ≫ R.map ((adj.homEquiv _ _).symm
        (T.map (adj.unit.app (R.obj b)) ≫ π (L.obj (R.obj b))) ≫ T'.map (adj.counit.app b)) =
      π b := by
  rw [R.map_comp, ← Category.assoc]
  refine (congrArg (· ≫ _) (((adj.homEquiv_apply _ _ _).symm).trans
    (Equiv.apply_symm_apply _ _))).trans ?_
  rw [Category.assoc, ← hπ, ← T.map_comp_assoc, adj.right_triangle_components, T.map_id,
    Category.id_comp]
  rfl

/-- The transposes of a natural family `T (R b) ⟶ R (T' b)`, as a natural transformation. -/
def Adjunction.transposeTrans (π : ∀ b, T.obj (R.obj b) ⟶ R.obj (T'.obj b))
    (hπ : ∀ {b b'} (φ : b ⟶ b'), T.map (R.map φ) ≫ π b' = π b ≫ R.map (T'.map φ)) :
    T ⋙ L ⟶ L ⋙ T' where
  app a := (adj.homEquiv _ _).symm (T.map (adj.unit.app a) ≫ π (L.obj a))
  naturality _ _ φ := adj.transpose_naturality π hπ φ

variable {DA : Type u₃} [Category.{v₃} DA] {DB : Type u₄} [Category.{v₄} DB]
  {Q : A ⥤ DA} {Q' : B ⥤ DB} {LD : DA ⥤ DB} {TD : DA ⥤ DA} {TD' : DB ⥤ DB}
  (γ : Q ⋙ TD ≅ T ⋙ Q) (γ' : Q' ⋙ TD' ≅ T' ⋙ Q') (ε : Q ⋙ LD ⟶ L ⋙ Q')
  (p : T ⋙ L ⟶ L ⋙ T') (τ : TD ⋙ LD ⟶ LD ⋙ TD')

/-- At `a`, the transformation `τ` is a lift of `p` through the comparisons `γ`, `γ'`, `ε`. -/
def IsDerivedLiftAt (a : A) : Prop :=
  τ.app (Q.obj a) ≫ TD'.map (ε.app a) ≫ γ'.hom.app (L.obj a) =
    LD.map (γ.hom.app a) ≫ ε.app (T.obj a) ≫ Q'.map (p.app a)

/-- Two composites of natural transformations agree at `c` if they do at `a` and `a ⟶ b ⟵ c`
becomes a zigzag of isomorphisms. -/
theorem isDerivedLiftAt_of_zigzag {a b c : A} (s : a ⟶ b) (t : c ⟶ b)
    (hs : IsIso (LD.map (TD.map (Q.map s)))) (ht : IsIso (Q'.map (T'.map (L.map t))))
    (h : IsDerivedLiftAt γ γ' ε p τ a) : IsDerivedLiftAt γ γ' ε p τ c := by
  unfold IsDerivedLiftAt at h ⊢
  let l : (Q ⋙ TD) ⋙ LD ⟶ L ⋙ T' ⋙ Q' :=
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft Q τ ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε _ ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft L γ'.hom
  let r : (Q ⋙ TD) ⋙ LD ⟶ L ⋙ T' ⋙ Q' :=
    Functor.whiskerRight γ.hom _ ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft T ε ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight p _ ≫
      (Functor.associator _ _ _).hom
  have hl (x) : l.app x = τ.app (Q.obj x) ≫ TD'.map (ε.app x) ≫ γ'.hom.app (L.obj x) := by
    simp [l]
  have hr (x) : r.app x = LD.map (γ.hom.app x) ≫ ε.app (T.obj x) ≫ Q'.map (p.app x) := by
    simp [r]
  rw [← hl, ← hr] at h ⊢
  have h₂ : l.app b = r.app b := by
    have : IsIso (((Q ⋙ TD) ⋙ LD).map s) := hs
    rw [← cancel_epi (((Q ⋙ TD) ⋙ LD).map s), l.naturality, r.naturality, h]
  have : IsIso ((L ⋙ T' ⋙ Q').map t) := ht
  rw [← cancel_mono ((L ⋙ T' ⋙ Q').map t), ← l.naturality, ← r.naturality, h₂]

/-- The mate of a lift is computed by the natural family on objects on which the derived
functor is computed by the functor. -/
theorem unit_comp_lift_comp_counit_eq {RD : DB ⥤ DA} (adjD : LD ⊣ RD)
    (η : R ⋙ Q ⟶ Q' ⋙ RD) (π : ∀ b, T.obj (R.obj b) ⟶ R.obj (T'.obj b))
    (hunit : ∀ a, adjD.unit.app (Q.obj a) ≫ RD.map (ε.app a) =
      Q.map (adj.unit.app a) ≫ η.app (L.obj a))
    (hcounit : ∀ b, LD.map (η.app b) ≫ adjD.counit.app (Q'.obj b) =
      ε.app (R.obj b) ≫ Q'.map (adj.counit.app b))
    (hp : ∀ b, adj.unit.app (T.obj (R.obj b)) ≫
      R.map (p.app (R.obj b) ≫ T'.map (adj.counit.app b)) = π b)
    (hτ : ∀ a, τ.app (Q.obj a) ≫ TD'.map (ε.app a) ≫ γ'.hom.app (L.obj a) =
      LD.map (γ.hom.app a) ≫ ε.app (T.obj a) ≫ Q'.map (p.app a)) (b : B) :
    γ.inv.app (R.obj b) ≫ TD.map (η.app b) ≫ adjD.unit.app (TD.obj (RD.obj (Q'.obj b))) ≫
        RD.map (τ.app (RD.obj (Q'.obj b)) ≫ TD'.map (adjD.counit.app (Q'.obj b))) =
      Q.map (π b) ≫ η.app (T'.obj b) ≫ RD.map (γ'.inv.app b) := by
  have hn := γ'.hom.naturality (adj.counit.app b)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hn
  have h₁ : τ.app (Q.obj (R.obj b)) ≫ TD'.map (LD.map (η.app b) ≫ adjD.counit.app (Q'.obj b)) =
      LD.map (γ.hom.app (R.obj b)) ≫ ε.app (T.obj (R.obj b)) ≫
        Q'.map (p.app (R.obj b) ≫ T'.map (adj.counit.app b)) ≫ γ'.inv.app b := by
    rw [hcounit, Functor.map_comp, ← cancel_mono (γ'.hom.app b)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Functor.id_obj,
      Category.comp_id]
    rw [hn, reassoc_of% hτ, Q'.map_comp]
  have hu := adjD.unit.naturality (TD.map (η.app b))
  have hτ' := τ.naturality (η.app b)
  have h₂ := adjD.unit.naturality (γ.hom.app (R.obj b))
  have h₄ := η.naturality (p.app (R.obj b) ≫ T'.map (adj.counit.app b))
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hu hτ' h₂ h₄
  rw [reassoc_of% hu, ← RD.map_comp, reassoc_of% hτ', ← Functor.map_comp, h₁,
    RD.map_comp, ← reassoc_of% h₂, Iso.inv_hom_id_app_assoc, RD.map_comp, RD.map_comp,
    reassoc_of% (hunit (T.obj (R.obj b))), ← reassoc_of% h₄, ← Q.map_comp_assoc, hp]

/-- **The projection formula for derived functors**: the mate of a lift of the transposes of a
natural family is invertible at an object computed by the functors, if the family is. -/
theorem isIso_unit_comp_lift_comp_counit_of_iso {RD : DB ⥤ DA} (adjD : LD ⊣ RD)
    (η : R ⋙ Q ⟶ Q' ⋙ RD) (π : ∀ b, T.obj (R.obj b) ⟶ R.obj (T'.obj b))
    (hπ : ∀ {b b'} (φ : b ⟶ b'), T.map (R.map φ) ≫ π b' = π b ≫ R.map (T'.map φ))
    (hunit : ∀ a, adjD.unit.app (Q.obj a) ≫ RD.map (ε.app a) =
      Q.map (adj.unit.app a) ≫ η.app (L.obj a))
    (hcounit : ∀ b, LD.map (η.app b) ≫ adjD.counit.app (Q'.obj b) =
      ε.app (R.obj b) ≫ Q'.map (adj.counit.app b))
    (hτ : ∀ a, IsDerivedLiftAt γ γ' ε (adj.transposeTrans π hπ) τ a)
    {b : B} {X : DB} (e : Q'.obj b ≅ X) [IsIso (η.app b)] [IsIso (η.app (T'.obj b))]
    [IsIso (Q.map (π b))] :
    IsIso (adjD.unit.app (TD.obj (RD.obj X)) ≫
      RD.map (τ.app (RD.obj X) ≫ TD'.map (adjD.counit.app X))) := by
  let c : RD ⋙ TD ⟶ TD' ⋙ RD :=
    (mateEquiv adjD adjD (.mk _ _ _ _ τ)).natTrans
  have hc (x : DB) : c.app x = adjD.unit.app (TD.obj (RD.obj x)) ≫
      RD.map (τ.app (RD.obj x) ≫ TD'.map (adjD.counit.app x)) := by
    simp [c]
  rw [← hc]
  refine (NatTrans.isIso_app_iff_of_iso c e).1 ?_
  have : IsIso (γ.inv.app (R.obj b) ≫ TD.map (η.app b) ≫ c.app (Q'.obj b)) := by
    rw [hc, unit_comp_lift_comp_counit_eq adj γ γ' ε (adj.transposeTrans π hπ) τ adjD η π hunit
      hcounit (fun b ↦ adj.unit_comp_transpose_comp_counit π hπ b) hτ b]
    infer_instance
  have := IsIso.of_isIso_comp_left (γ.inv.app (R.obj b)) (TD.map (η.app b) ≫ c.app (Q'.obj b))
  exact IsIso.of_isIso_comp_left (TD.map (η.app b)) _

end CategoryTheory
