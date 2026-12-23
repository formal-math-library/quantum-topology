import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Basic
import Canon.Lemmas.FactorizationHomology.Properties.Exact
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceRetraction

/-!
# The active cubes over a family of pieces

In the slice over a family of pieces the families of cubes with a map that sends no cube to the
base point are right anodyne in all families of cubes: forgetting the cubes sent to the base
point is a deformation onto them.

## Main definitions

* `FactorizationHomology.CubeCollage.cubesSlice`
* `FactorizationHomology.CubeCollage.activeSlice`

## Main results

* `FactorizationHomology.CubeCollage.rightAnodyne_activeSlice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FrFam

universe w

variable (X : FrFam.{w} n) {k : ℕ} {e : Fin k → Fin X.card}

/-- The inclusion of the members at the points in the image of an injective map. -/
def partIncl (he : Function.Injective e) : of.{w} (X.piece ∘ e) ⟶ X :=
  ⟨fun a => Sum.inr ⟨e a, Emb1.id _⟩, fun _ _ _ _ _ hne h h' => absurd (he
    ((congrArg Sigma.fst (Sum.inr.inj h)).trans (congrArg Sigma.fst (Sum.inr.inj h')).symm)) hne⟩

/-- A member is itself at its point. -/
def idTo {a : Fin k} {i : Fin X.card} (h : e a = i) : Emb1 (X.piece i) ((X.piece ∘ e) a) :=
  h ▸ Emb1.id _

open scoped Classical in
/-- The projection onto the members at the points in the image of an injective map. -/
def partProj (_he : Function.Injective e) : X ⟶ of.{w} (X.piece ∘ e) :=
  ⟨fun i => if h : ∃ a, e a = i then Sum.inr ⟨h.choose, idTo X h.choose_spec⟩
    else Sum.inl PUnit.unit, fun i i' a ε ε' hne h h' => by
    have key : ∀ (i : Fin X.card) (ε : Emb1 (X.piece i) ((X.piece ∘ e) a)),
        (if h : ∃ a, e a = i then (Sum.inr ⟨h.choose, idTo X h.choose_spec⟩ :
          Slot (X.piece i) (of.{w} (X.piece ∘ e))) else Sum.inl PUnit.unit) = Sum.inr ⟨a, ε⟩ →
          e a = i := fun i ε hi => by
      by_cases hex : ∃ b, e b = i
      · rw [dif_pos hex] at hi
        have h2 : hex.choose = a := congrArg Sigma.fst (Sum.inr.inj hi)
        rw [← h2]
        exact hex.choose_spec
      · rw [dif_neg hex] at hi
        exact absurd hi (by simp)
    exact absurd ((key i ε h).symm.trans (key i' ε' h')) hne⟩

theorem partProj_apply (he : Function.Injective e) (a : Fin k) :
    (partProj X he).1 (e a) = Sum.inr ⟨a, Emb1.id _⟩ := by
  have hex : ∃ b, e b = e a := ⟨a, rfl⟩
  refine (dif_pos hex).trans ?_
  have key : ∀ (b : Fin k) (h : e b = e a), (Sum.inr ⟨b, idTo X h⟩ :
      Slot (X.piece (e a)) (of.{w} (X.piece ∘ e))) = Sum.inr ⟨a, Emb1.id _⟩ := by
    intro b h
    obtain rfl := he h
    rfl
  exact key _ _

theorem partProj_apply_of_forall (he : Function.Injective e) {i : Fin X.card}
    (h : ∀ a, e a ≠ i) : (partProj X he).1 i = Sum.inl PUnit.unit :=
  dif_neg fun ⟨a, ha⟩ => h a ha

theorem partIncl_comp_partProj (he : Function.Injective e) :
    partIncl X he ≫ partProj X he = 𝟙 _ :=
  Subtype.ext (funext fun a => by
    refine (comp_val _ _ a).trans ((Slot.comp_inr_inr _ (e a) _ (partProj_apply X he a)).trans ?_)
    rw [Emb1.id_comp]
    rfl)

/-- A morphism that sends the other members to the base point does not change under the
idempotent of a part. -/
theorem partProj_comp_partIncl_comp (he : Function.Injective e) {Y : FrFam.{w} n} (g : X ⟶ Y)
    (hg : ∀ i, (∀ a, e a ≠ i) → Hom.index g i = none) :
    (partProj X he ≫ partIncl X he) ≫ g = g :=
  Subtype.ext (funext fun i => by
    rw [comp_val, comp_val]
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [partProj_apply]
      refine (congrArg (Slot.comp g.1) (Slot.comp_inr_inr (partIncl X he).1 a _
        (show (partIncl X he).1 a = Sum.inr ⟨e a, Emb1.id _⟩ from rfl))).trans ?_
      rw [Emb1.id_comp]
      rcases hgi : g.1 (e a) with u | ⟨j, ε⟩
      · exact Slot.comp_inr_inl _ _ _ hgi
      · refine (Slot.comp_inr_inr _ _ _ hgi).trans ?_
        rw [Emb1.comp_id]
    · have hi' : ∀ a, e a ≠ i := fun a ha => hi ⟨a, ha⟩
      rw [partProj_apply_of_forall X he hi', Slot.comp_inl, Slot.comp_inl]
      exact (Hom.eq_inl_of_index g (hg i hi')).symm)

theorem isRectilinear_partIncl (he : Function.Injective e) (hX : Hom.IsRectilinear (𝟙 X)) :
    Hom.IsRectilinear (partIncl X he) :=
  fun a => hX (e a)

theorem isRectilinear_partProj (he : Function.Injective e) (hX : Hom.IsRectilinear (𝟙 X)) :
    Hom.IsRectilinear (partProj X he) := fun i => by
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    rw [partProj_apply]
    exact hX (e a)
  · rw [partProj_apply_of_forall X he fun a ha => hi ⟨a, ha⟩]
    exact trivial

end FrFam

namespace CubeCollage

open Canon Canon.coherentNerve

variable {k : ℕ}

/-- A morphism as a vertex of the space of morphisms. -/
def homVertex {X Y : CubeCollage n} (f : X ⟶ Y) : (X ⟶[SSet.{0}] Y).obj (op ⦋0⦌) :=
  TopCat.toSSetObj₀Equiv.symm f

theorem homAt_homVertex {X Y : CubeCollage n} (f : X ⟶ Y)
    (t : stdSimplex ℝ (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :
    homAt (homVertex f) t = f :=
  rfl

theorem homAt_constAt {X Y : CubeCollage n} (f : X ⟶ Y) {L : SimplexCategoryᵒᵖ}
    (t : stdSimplex ℝ (Fin (L.unop.len + 1))) :
    homAt (constAt (homVertex f) L) t = f :=
  rfl

theorem toGamma_map_homVertex {X Y : CubeCollage n} (f : X ⟶ Y) :
    (toGamma n).map (homVertex f) = indexMap f :=
  congrArg indexMap (homAt_homVertex f _)

/-- The part of an object at the points in the image of an injective map. -/
def partObj (B : CubeCollage n) (e : Fin k → Fin (index B).card) : CubeCollage n :=
  match B, e with
  | Sum.inl _, _ => cubesObj n k
  | Sum.inr X, e => familyObj (FrFam.of (X.piece ∘ e))

/-- The inclusion of a part. -/
def partInclHom (B : CubeCollage n) {e : Fin k → Fin (index B).card}
    (he : Function.Injective e) : partObj B e ⟶ B :=
  match B, e, he with
  | Sum.inl l, _, he =>
    ⟨FrFam.partIncl (cubes n l) he,
      fun _ _ => FrFam.isRectilinear_partIncl _ he (isRectilinear_id_cubes l), fun _ => rfl⟩
  | Sum.inr X, _, he =>
    ⟨FrFam.partIncl X he, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- The projection onto a part. -/
def partProjHom (B : CubeCollage n) {e : Fin k → Fin (index B).card}
    (he : Function.Injective e) : B ⟶ partObj B e :=
  match B, e, he with
  | Sum.inl l, _, he =>
    ⟨FrFam.partProj (cubes n l) he,
      fun _ _ => FrFam.isRectilinear_partProj _ he (isRectilinear_id_cubes l), fun _ => rfl⟩
  | Sum.inr X, _, he =>
    ⟨FrFam.partProj X he, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem partInclHom_comp_partProjHom (B : CubeCollage n) {e : Fin k → Fin (index B).card}
    (he : Function.Injective e) : partInclHom B he ≫ partProjHom B he = 𝟙 _ := by
  rcases B with l | X
  · exact Subtype.ext (FrFam.partIncl_comp_partProj (cubes n l) he)
  · exact Subtype.ext (FrFam.partIncl_comp_partProj X he)

/-- The part of an object at the points in the image of an injective map, as a retract. -/
def part (B : CubeCollage n) {e : Fin k → Fin (index B).card} (he : Function.Injective e) :
    Retract B where
  obj := partObj B e
  incl := homVertex (partInclHom B he)
  proj := homVertex (partProjHom B he)
  incl_proj := homAt_ext fun t => (homAt_comp _ _ t).trans (partInclHom_comp_partProjHom B he)

variable {A B : CubeCollage n} {e : Fin k → Fin (index A).card} (he : Function.Injective e)

theorem indexMap_part_incl_ne_none {Z : SegalGamma} (φ : index A ⟶ Z)
    (hφ : ∀ a, φ.toFun (e a) ≠ none) :
    ∀ i, ((toGamma n).map (part A he).incl ≫ φ).toFun i ≠ none := by
  rw [show (toGamma n).map (part A he).incl = indexMap (partInclHom A he) from
    toGamma_map_homVertex _]
  rcases A with l | X <;> exact hφ

theorem indexMap_part_proj_eq_none {j : Fin (index A).card} (hj : ∀ a, e a ≠ j) :
    (indexMap (partProjHom A he)).toFun j = none := by
  rcases A with l | X
  · exact congrArg FrFam.Slot.index (FrFam.partProj_apply_of_forall (cubes n l) he hj)
  · exact congrArg FrFam.Slot.index (FrFam.partProj_apply_of_forall X he hj)

theorem idem_part_comp {L : SimplexCategoryᵒᵖ} (h : (A ⟶[SSet.{0}] B).obj L)
    (hh : ∀ i, (∀ a, e a ≠ i) → ((toGamma n).map h).toFun i = none) :
    compAt ((part A he).idem L) h = h := by
  refine homAt_ext fun t => ?_
  refine (homAt_comp _ _ t).trans ((congrArg (· ≫ _) (homAt_comp _ _ t)).trans ?_)
  show (partProjHom A he ≫ partInclHom A he) ≫ homAt h t = homAt h t
  have hg : ∀ i, (∀ a, e a ≠ i) → (indexMap (homAt h t)).toFun i = none := fun i hi => by
    rw [indexMap_homAt_eq h t (stdSimplex.vertex 0)]
    exact hh i hi
  rcases A with l | X
  · exact Subtype.ext (FrFam.partProj_comp_partIncl_comp (cubes n l) he _ hg)
  · exact Subtype.ext (FrFam.partProj_comp_partIncl_comp X he _ hg)

/-- The points kept by a map of pointed sets, by position. -/
def keptPoints {Z : SegalGamma} (φ : index B ⟶ Z) :
    Fin (Finset.univ.filter fun i : Fin (index B).card => φ.toFun i ≠ none).card →
      Fin (index B).card :=
  (Finset.univ.filter fun i : Fin (index B).card => φ.toFun i ≠ none).orderEmbOfFin rfl

theorem keptPoints_injective {Z : SegalGamma} (φ : index B ⟶ Z) :
    Function.Injective (keptPoints φ) :=
  (Finset.orderEmbOfFin _ rfl).injective

theorem keptPoints_ne_none {Z : SegalGamma} (φ : index B ⟶ Z) (a) :
    φ.toFun (keptPoints φ a) ≠ none :=
  (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl a)).2

theorem exists_keptPoints {Z : SegalGamma} {φ : index B ⟶ Z} {i : Fin (index B).card}
    (h : φ.toFun i ≠ none) : ∃ a, keptPoints φ a = i := by
  have h' : i ∈ Set.range (keptPoints φ) := by
    rw [keptPoints, Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩
  exact h'

open scoped Classical in
/-- The retract on the points kept by a map of pointed sets; all of the object if none is
forgotten. -/
def keptRetract {Z : SegalGamma} (φ : index B ⟶ Z) : coherentNerve.Retract B :=
  if ∀ i, φ.toFun i ≠ none then coherentNerve.Retract.refl B else part B (keptPoints_injective φ)

theorem keptRetract_proj_eq_none {Z : SegalGamma} {φ : index B ⟶ Z} {j : Fin (index B).card}
    (h : φ.toFun j = none) : ((toGamma n).map (keptRetract φ).proj).toFun j = none := by
  have key : ∀ (D : coherentNerve.Retract B), D = part B (keptPoints_injective φ) →
      ((toGamma n).map D.proj).toFun j = none := by
    rintro _ rfl
    rw [show (toGamma n).map (part B (keptPoints_injective φ)).proj =
      indexMap (partProjHom B (keptPoints_injective φ)) from toGamma_map_homVertex _]
    exact indexMap_part_proj_eq_none _ fun a ha => keptPoints_ne_none φ a (ha ▸ h)
  exact key _ (if_neg fun hall => hall j h)

theorem idem_keptRetract_comp {L : SimplexCategoryᵒᵖ} {Z : SegalGamma} (φ : index A ⟶ Z)
    (h : (A ⟶[SSet.{0}] B).obj L)
    (hh : ∀ i, φ.toFun i = none → ((toGamma n).map h).toFun i = none) :
    compAt ((keptRetract φ).idem L) h = h := by
  by_cases hall : ∀ i, φ.toFun i ≠ none
  · rw [show keptRetract φ = coherentNerve.Retract.refl A from if_pos hall,
      coherentNerve.Retract.idem_refl]
    exact coherentTriangle.eId_comp_apply _
  · rw [show keptRetract φ = part A (keptPoints_injective φ) from if_neg hall]
    refine idem_part_comp _ h fun i hi => hh i ?_
    by_contra hne
    obtain ⟨a, ha⟩ := exists_keptPoints hne
    exact hi a ha

/-- Forgetting the members without a target retracts the slice over a vertex. -/
def activeRetraction (v : (nerve n) _⦋0⦌) : SliceRetraction (toGamma n) v where
  Fixed φ := ∀ i, φ.toFun i ≠ none
  retract φ := keptRetract φ
  retract_eq_refl h := if_pos h
  fixed_retract {B} φ := by
    by_cases hall : ∀ i, φ.toFun i ≠ none
    · have key : ∀ D : coherentNerve.Retract B, D = coherentNerve.Retract.refl B →
          ∀ i, ((toGamma n).map D.incl ≫ φ).toFun i ≠ none := by
        rintro _ rfl
        intro i
        have h : (toGamma n).map (coherentNerve.Retract.refl B).incl ≫ φ = φ :=
          (congrArg (· ≫ φ) ((toGamma n).map_id B (op ⦋0⦌))).trans (Category.id_comp φ)
        exact (congrArg (fun g => g.toFun i) h).trans_ne (hall i)
      exact key _ (if_pos hall)
    · have key : ∀ D : coherentNerve.Retract B, D = part B (keptPoints_injective φ) →
          ∀ i, ((toGamma n).map D.incl ≫ φ).toFun i ≠ none := by
        rintro _ rfl
        exact indexMap_part_incl_ne_none _ φ (keptPoints_ne_none φ)
      exact key _ (if_neg hall)
  fixed_point i := Option.some_ne_none i
  absorb {A B L} f φ := by
    refine idem_keptRetract_comp _ _ fun i hi => ?_
    have e : (toGamma n).map (compAt f (constAt (keptRetract φ).proj L)) =
        (toGamma n).map f ≫ (toGamma n).map (keptRetract φ).proj :=
      ((toGamma n).map_comp _ _).trans
        (congrArg ((toGamma n).map f ≫ ·) ((toGamma n).map_restrict _ _))
    change (((toGamma n).map f).toFun i).bind φ.toFun = none at hi
    rw [e]
    show (((toGamma n).map f).toFun i).bind ((toGamma n).map (keptRetract φ).proj).toFun = none
    rcases hf : ((toGamma n).map f).toFun i with - | j
    · rfl
    · rw [hf] at hi
      exact keptRetract_proj_eq_none hi

/-- The families of cubes in the slice over a family of pieces. -/
abbrev cubesSlice (X : FrFam.{0} n) : (SSet.overVertex (familyVertex X)).Subcomplex :=
  SliceRetraction.objSlice IsCubes (familyVertex X)

/-- The families of cubes with a map sending no cube to the base point in the slice over a
family of pieces. -/
abbrev activeSlice (X : FrFam.{0} n) : (SSet.overVertex (familyVertex X)).Subcomplex :=
  (activeRetraction (familyVertex X)).fixedSlice IsCubes

theorem activeSlice_le (X : FrFam.{0} n) : activeSlice X ≤ cubesSlice X :=
  SliceRetraction.fixedSlice_le _

/-- The active cubes over a family are right anodyne in all cubes over it. -/
theorem rightAnodyne_activeSlice (X : FrFam.{0} n) :
    SSet.rightAnodyne (SSet.Subcomplex.homOfLE (activeSlice_le X)) :=
  (activeRetraction (familyVertex X)).rightAnodyne_fixedSlice fun {B} φ hB => by
    show IsCubes (keptRetract φ).obj
    unfold keptRetract
    split_ifs
    · exact hB
    · rcases B with l | X'
      · rfl
      · exact hB

end CubeCollage

end FactorizationHomology
