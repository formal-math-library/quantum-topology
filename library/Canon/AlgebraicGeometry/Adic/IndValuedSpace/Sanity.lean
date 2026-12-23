import Canon.AlgebraicGeometry.Adic.IndValuedSpace
import Canon.AlgebraicGeometry.Adic.ValuedRingedSpace.Sanity

/-!
# Tests for continuous valuations on ind-topological rings

* Continuous valuations on a constant ind-ring `B` are the points of `Cont(B)`; supports pull back.
* The datum `|·(x)|` of an object of `(V)_ind` is exactly a continuous valuation on the ind-stalk.
* Examples: the ind-valued points `(pt, R, v)`, among them the point of `ℚ₂`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Limits

universe u

/-- Topological rings, as constant ind-systems, form a full subcategory of
ind-topological rings. -/
theorem TopCommRingCat.ind_yoneda_full_faithful :
    (Ind.yoneda (C := TopCommRingCat.{u})).Full ∧ (Ind.yoneda (C := TopCommRingCat.{u})).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- Characterisation (compactness): for a topological ring `B`, `A ↦ A(B) = Hom(B, A)` on
ind-topological rings commutes with small filtered colimits, so
`Hom(B, ⸢lim⸣ Aᵢ) = colim Hom(B, Aᵢ)`. -/
theorem TopCommRingCat.ind_evaluation_preservesFilteredColimits (B : TopCommRingCat.{u})
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J
      (Ind.inclusion TopCommRingCat.{u} ⋙ (evaluation _ (Type u)).obj (op B)) :=
  inferInstance

namespace AlgebraicGeometry

open ValuedPoint

/-- Characterisation: the support of `|·|_{φ∘g}` is the preimage under `g` of that of `|·|_φ`. -/
theorem IndContinuousValuation.vle_zero_map {A : Ind TopCommRingCat.{u}}
    (v : IndContinuousValuation A) {B B' : TopCommRingCat.{u}} (g : B' ⟶ B)
    (φ : ((Ind.inclusion _).obj A).obj (op B)) :
    {a : B' | (v.rel B' (((Ind.inclusion _).obj A).map g.op φ)).vle a 0} =
      g ⁻¹' {b : B | (v.rel B φ).vle b 0} := by
  ext a
  have h := v.vle_map_iff g φ a 0
  rw [show g 0 = 0 from g.1.map_zero] at h
  exact h

/-- Degenerate case: an ind-topological ring receiving a map from the zero ring carries no
continuous valuation. -/
theorem IndContinuousValuation.isEmpty_of_subsingleton (A : Ind TopCommRingCat.{u})
    (B : TopCommRingCat.{u}) [Subsingleton B] (φ : ((Ind.inclusion _).obj A).obj (op B)) :
    IsEmpty (IndContinuousValuation A) := by
  refine ⟨fun v => ?_⟩
  let _i : ValuativeRel B := v.rel B φ
  exact ValuativeRel.not_vle_one_zero (R := B)
    (by simp only [Subsingleton.elim (1 : B) 0, ValuativeRel.vle_refl])

namespace IndContinuousValuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- The valuation `a ↦ v (φ a)` on `B`, for `φ : B → R`, as a valuative relation. -/
@[instance_reducible]
def relOf {B R : TopCommRingCat.{u}} (v : Valuation R Γ) (φ : B ⟶ R) : ValuativeRel B :=
  ValuativeRel.ofValuation (v.comap φ.1)

theorem relOf_isContinuous {B R : TopCommRingCat.{u}} (v : Valuation R Γ) (hv : v.IsContinuous)
    (φ : B ⟶ R) : (relOf v φ).IsContinuous := fun b => by
  have h := (hv (φ.1 b)).preimage φ.2
  convert h using 1
  ext a
  exact not_le

/-- The continuous valuation on the constant ind-ring `Ind.yoneda R` induced by a continuous
valuation `v` on `R`: `|·|_φ = v ∘ φ` for `φ : B → R`. -/
def indOf (R : TopCommRingCat.{u}) (v : Valuation R Γ) (hv : v.IsContinuous) :
    IndContinuousValuation (Ind.yoneda.obj R) where
  rel _ φ := relOf v φ
  isContinuous _ φ := relOf_isContinuous v hv φ
  vle_map_iff _ _ _ _ := Iff.rfl

/-- The continuous valuation on `Ind.yoneda B` induced by a point of `Cont(B)`. -/
def ofCont (B : TopCommRingCat.{u}) (w : Cont B) : IndContinuousValuation (Ind.yoneda.obj B) :=
  letI := w.1
  indOf B (ValuativeRel.valuation B) fun b => by
    have h := w.2 b
    convert h using 1
    ext a
    exact lt_iff_not_ge.trans
      (not_congr (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation B) b a).symm)

/-- On `Ind.yoneda B`, `|a|_φ ≤ |b|_φ ↔ |φ a|_{𝟙} ≤ |φ b|_{𝟙}`. -/
theorem rel_yoneda_vle {B B' : TopCommRingCat.{u}} (v : IndContinuousValuation (Ind.yoneda.obj B))
    (φ : B' ⟶ B) (a b : B') : (v.rel B' φ).vle a b ↔ (v.rel B (𝟙 B)).vle (φ a) (φ b) := by
  have h := v.vle_map_iff φ (𝟙 B) a b
  rwa [show ((Ind.inclusion _).obj (Ind.yoneda.obj B)).map φ.op (𝟙 B) = φ from
    Category.comp_id φ] at h

/-- Characterisation: for a topological ring `B`, continuous valuations on the constant ind-ring
`Ind.yoneda B` are the points of `Cont(B)`: `v ↦ |·|_{𝟙_B}` is a bijection. -/
theorem bijective_rel_yoneda (B : TopCommRingCat.{u}) :
    Function.Bijective fun v : IndContinuousValuation (Ind.yoneda.obj B) =>
      (⟨v.rel B (𝟙 B), v.isContinuous B (𝟙 B)⟩ : Cont B) := by
  refine ⟨fun v w h => ?_, fun w => ⟨ofCont B w, ?_⟩⟩
  · have h1 : v.rel B (𝟙 B) = w.rel B (𝟙 B) := congrArg Subtype.val h
    refine IndContinuousValuation.ext (funext fun B' => funext fun φ => ?_)
    refine ValuativeRel.ext (funext fun a => funext fun b => propext ?_)
    rw [rel_yoneda_vle v φ a b, rel_yoneda_vle w φ a b, h1]
  · refine Subtype.ext (ValuativeRel.ext (funext fun a => funext fun b => propext ?_))
    let _ := w.1
    exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation B) a b).symm

theorem inclusion_map_yoneda_map_app {B R S : TopCommRingCat.{u}} (r : R ⟶ S) (φ : B ⟶ R) :
    ((Ind.inclusion _).map (Ind.yoneda.map r)).app (op B) φ = φ ≫ r :=
  congrArg (fun t => t.app (op B) φ) (Ind.yonedaCompInclusion.hom.naturality r)

theorem relOf_inclusion_map_yoneda_map {B R S : TopCommRingCat.{u}} (w : Valuation S Γ)
    (r : R ⟶ S) (φ : B ⟶ R) :
    relOf w (((Ind.inclusion _).map (Ind.yoneda.map r)).app (op B) φ) = relOf (w.comap r.1) φ :=
  congrArg (relOf w) (inclusion_map_yoneda_map_app r φ)

/-- Pulling back along `f ≫ g` is pulling back along `g`, then along `f`. -/
theorem comap_comp {A A' A'' : Ind TopCommRingCat.{u}} (f : A ⟶ A') (g : A' ⟶ A'')
    (v : IndContinuousValuation A'') : v.comap (f ≫ g) = (v.comap g).comap f := by
  ext B φ : 3
  change v.rel B (((Ind.inclusion _).map (f ≫ g)).app (op B) φ) =
    v.rel B (((Ind.inclusion _).map g).app (op B) (((Ind.inclusion _).map f).app (op B) φ))
  rw [Functor.map_comp, NatTrans.comp_app]
  rfl

end IndContinuousValuation

open IndContinuousValuation

namespace IndValuedTopRingedSpace

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- The valued point `(pt, R, v)` with its sheaf made ind-constant: `𝒪(U) = Ind.yoneda (U → R)`
and `|·(x)|` on `𝒪(U)` induced by `g ↦ v (g x)`. -/
def indValuedPoint (R : TopCommRingCat.{u}) (v : Valuation R Γ) (hv : v.IsContinuous) :
    IndValuedTopRingedSpace.{u} where
  carrier := pt
  presheaf := fnPresheaf R pt ⋙ Ind.yoneda
  IsSheaf := TopCat.Presheaf.isSheaf_on_punit_of_isTerminal _
    (IsTerminal.isTerminalObj Ind.yoneda _ (fnPresheafBotIsTerminal R pt))
  valuation x U hx :=
    indOf ((fnPresheaf R pt).obj (op U)) (v.comap (evalHom R pt hx).1)
      (isContinuous_comap v hv _)
  valuation_map x U V i hx := by
    ext B φ : 3
    exact relOf_inclusion_map_yoneda_map _ _ φ

/-- A morphism of `(V)_ind` between ind-valued points from a map of rings matching the
valuations. -/
def indValuedPointHom {R S : TopCommRingCat.{u}} (f : R ⟶ S) (v : Valuation S Γ)
    (hv : v.IsContinuous) :
    IndValuedTopRingedSpace.Hom (indValuedPoint S v hv)
      (indValuedPoint R (v.comap f.1) (isContinuous_comap v hv f)) where
  hom := { base := 𝟙 pt, c := Functor.whiskerRight (pointHom f) Ind.yoneda }
  valuation_comap x V hx := by
    ext B φ : 3
    exact relOf_inclusion_map_yoneda_map _ _ φ

/-- Non-degenerate case: the ind-valued point `(pt, R, v)` is an object of `(V)_ind` whose
valuation at the point, on `𝒪(U) = Ind.yoneda (U → R)`, is the pullback of `v` along evaluation
at the point. -/
theorem indValuedPoint_valuation (R : TopCommRingCat.{u}) (v : Valuation R Γ)
    (hv : v.IsContinuous) (x : pt.{u}) (U : Opens pt.{u}) (hx : x ∈ U) :
    (indValuedPoint R v hv).valuation x U hx =
      (indOf R v hv).comap (Ind.yoneda.map (evalHom R pt hx)) := by
  ext B φ : 3
  exact (relOf_inclusion_map_yoneda_map v (evalHom R pt hx) φ).symm

/-- Degenerate case: at a point `x ∈ U` of an object of `(V)_ind`, no topological zero ring maps
to `𝒪_X(U)` (it carries the continuous valuation `|·(x)|`). -/
theorem isEmpty_of_subsingleton (X : IndValuedTopRingedSpace.{u}) (x : X.carrier)
    (U : Opens X.carrier) (hx : x ∈ U) (B : TopCommRingCat.{u}) [Subsingleton B] :
    IsEmpty (((Ind.inclusion _).obj (X.presheaf.obj (op U))).obj (op B)) :=
  ⟨fun φ => (IndContinuousValuation.isEmpty_of_subsingleton _ B φ).false (X.valuation x U hx)⟩

variable (X : IndValuedTopRingedSpace.{u}) (x : X.carrier)

/-- The families `|·(x)|` on the `𝒪_X(U)`, `x ∈ U`, compatible with restriction: the datum of
`IndValuedTopRingedSpace.valuation`. -/
abbrev CompatibleFamily : Type (u + 1) :=
  {v : ∀ U : Opens X.carrier, x ∈ U → IndContinuousValuation (X.presheaf.obj (op U)) //
    ∀ {U V : Opens X.carrier} (i : V ⟶ U) (hx : x ∈ V),
      (v V hx).comap (X.presheaf.map i.op) = v U (i.le hx)}

/-- The restrictions of a continuous valuation on the ind-stalk
`𝒪_{X,x} = colim_{U ∋ x} 𝒪_X(U)` (a filtered colimit in `Ind TopCommRingCat`) to the `𝒪_X(U)`. -/
def stalkRestrict
    (w : IndContinuousValuation (colimit ((OpenNhds.inclusion x).op ⋙ X.presheaf))) :
    CompatibleFamily X x :=
  ⟨fun U hx => w.comap
      (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf) (op (⟨U, hx⟩ : OpenNhds x))),
    fun {U V} i hx => (comap_comp _ _ w).symm.trans (congrArg (w.comap ·)
      (colimit.w ((OpenNhds.inclusion x).op ⋙ X.presheaf)
        (homOfLE (i.le : V ≤ U) : (⟨V, hx⟩ : OpenNhds x) ⟶ ⟨U, i.le hx⟩).op))⟩

variable {X x}

/-- Every element of `𝒪_{X,x}(B)` comes from some `𝒪_X(U)(B)`, `x ∈ U` (compactness of `B`). -/
theorem exists_stalk_ι (B : TopCommRingCat.{u})
    (φ : ((Ind.inclusion _).obj (colimit ((OpenNhds.inclusion x).op ⋙ X.presheaf))).obj (op B)) :
    ∃ j ψ, ((Ind.inclusion _).map
      (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf) j)).app (op B) ψ = φ :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves
    (Ind.inclusion TopCommRingCat.{u} ⋙ (evaluation _ (Type u)).obj (op B))
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf))) φ

/-- Two elements of the `𝒪_X(U)(B)` with the same image in `𝒪_{X,x}(B)` agree on a smaller
neighbourhood of `x` (filtered colimit of sets). -/
theorem exists_of_stalk_ι_eq (B : TopCommRingCat.{u}) {j k : (OpenNhds x)ᵒᵖ}
    (ψ : ((Ind.inclusion _).obj (((OpenNhds.inclusion x).op ⋙ X.presheaf).obj j)).obj (op B))
    (ψ' : ((Ind.inclusion _).obj (((OpenNhds.inclusion x).op ⋙ X.presheaf).obj k)).obj (op B))
    (h : ((Ind.inclusion _).map
        (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf) j)).app (op B) ψ =
      ((Ind.inclusion _).map
        (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf) k)).app (op B) ψ') :
    ∃ (l : _) (f : j ⟶ l) (g : k ⟶ l),
      ((Ind.inclusion _).map (((OpenNhds.inclusion x).op ⋙ X.presheaf).map f)).app (op B) ψ =
        ((Ind.inclusion _).map (((OpenNhds.inclusion x).op ⋙ X.presheaf).map g)).app (op B) ψ' :=
  (Types.FilteredColimit.isColimit_eq_iff _ (isColimitOfPreserves
    (Ind.inclusion TopCommRingCat.{u} ⋙ (evaluation _ (Type u)).obj (op B))
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)))).1 h

/-- The members of a compatible family agree on elements with the same image in the stalk. -/
theorem CompatibleFamily.rel_eq (v : CompatibleFamily X x) (B : TopCommRingCat.{u})
    {j k : (OpenNhds x)ᵒᵖ}
    (ψ : ((Ind.inclusion _).obj (((OpenNhds.inclusion x).op ⋙ X.presheaf).obj j)).obj (op B))
    (ψ' : ((Ind.inclusion _).obj (((OpenNhds.inclusion x).op ⋙ X.presheaf).obj k)).obj (op B))
    (h : ((Ind.inclusion _).map
        (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf) j)).app (op B) ψ =
      ((Ind.inclusion _).map
        (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf) k)).app (op B) ψ') :
    (v.1 j.unop.1 j.unop.2).rel B ψ = (v.1 k.unop.1 k.unop.2).rel B ψ' := by
  obtain ⟨l, f, g, hfg⟩ := exists_of_stalk_ι_eq B ψ ψ' h
  have hf := congrArg (fun w => w.rel B ψ)
    (v.2 ((OpenNhds.inclusion x).map f.unop) l.unop.2)
  have hg := congrArg (fun w => w.rel B ψ')
    (v.2 ((OpenNhds.inclusion x).map g.unop) l.unop.2)
  exact hf.symm.trans ((congrArg ((v.1 l.unop.1 l.unop.2).rel B) hfg).trans hg)

/-- The relation at `φ ∈ 𝒪_{X,x}(B)` of the valuation glued from a compatible family. -/
@[instance_reducible]
def CompatibleFamily.stalkRel (v : CompatibleFamily X x) (B : TopCommRingCat.{u})
    (φ : ((Ind.inclusion _).obj (colimit ((OpenNhds.inclusion x).op ⋙ X.presheaf))).obj (op B)) :
    ValuativeRel B :=
  (v.1 (exists_stalk_ι B φ).choose.unop.1 (exists_stalk_ι B φ).choose.unop.2).rel B
    (exists_stalk_ι B φ).choose_spec.choose

theorem CompatibleFamily.stalkRel_ι (v : CompatibleFamily X x) (B : TopCommRingCat.{u})
    (j : (OpenNhds x)ᵒᵖ)
    (ψ : ((Ind.inclusion _).obj (((OpenNhds.inclusion x).op ⋙ X.presheaf).obj j)).obj (op B)) :
    v.stalkRel B (((Ind.inclusion _).map
      (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf) j)).app (op B) ψ) =
      (v.1 j.unop.1 j.unop.2).rel B ψ :=
  v.rel_eq B _ _ (exists_stalk_ι B _).choose_spec.choose_spec

/-- The continuous valuation on the ind-stalk glued from a compatible family. -/
def CompatibleFamily.toStalk (v : CompatibleFamily X x) :
    IndContinuousValuation (colimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)) where
  rel := v.stalkRel
  isContinuous B φ := (v.1 _ _).isContinuous B _
  vle_map_iff {B B'} g φ a b := by
    obtain ⟨j, ψ, rfl⟩ := exists_stalk_ι B φ
    rw [← NatTrans.naturality_apply, v.stalkRel_ι, v.stalkRel_ι]
    exact (v.1 j.unop.1 j.unop.2).vle_map_iff g ψ a b

variable (X x)

/-- Characterisation: the datum `|·(x)|` of an object of `(V)_ind` (continuous valuations on the
`𝒪_X(U)`, `x ∈ U`, compatible with restriction) is a continuous valuation on the stalk: restriction
from the ind-stalk `𝒪_{X,x} = colim_{U ∋ x} 𝒪_X(U)` to compatible families is a bijection. -/
theorem bijective_stalkRestrict : Function.Bijective (stalkRestrict X x) := by
  refine ⟨fun w₁ w₂ h => ?_, fun v => ⟨v.toStalk, ?_⟩⟩
  · ext B φ : 3
    obtain ⟨j, ψ, rfl⟩ := exists_stalk_ι B φ
    exact congrArg (fun v : CompatibleFamily X x => (v.1 j.unop.1 j.unop.2).rel B ψ) h
  · refine Subtype.ext (funext fun U => funext fun hx => ?_)
    ext B ψ : 3
    exact v.stalkRel_ι B (op ⟨U, hx⟩) ψ

/-- Characterisation: `|·(x)|` is a continuous valuation on the ind-stalk
`𝒪_{X,x} = colim_{U ∋ x} 𝒪_X(U)`: there is exactly one whose restriction to every `𝒪_X(U)`,
`x ∈ U`, is `X.valuation x U`. -/
theorem existsUnique_stalkValuation :
    ∃! w : IndContinuousValuation (colimit ((OpenNhds.inclusion x).op ⋙ X.presheaf)),
      ∀ (U : Opens X.carrier) (hx : x ∈ U),
        w.comap (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩)) =
          X.valuation x U hx := by
  obtain ⟨w, hw⟩ := (bijective_stalkRestrict X x).2 ⟨fun U hx => X.valuation x U hx,
    fun i hx => X.valuation_map x i hx⟩
  refine ⟨w, fun U hx => congrArg (fun v : CompatibleFamily X x => v.1 U hx) hw,
    fun w' hw' => (bijective_stalkRestrict X x).1 ((Subtype.ext ?_).trans hw.symm)⟩
  exact funext fun U => funext fun hx => hw' U hx

end IndValuedTopRingedSpace


open ValuedPoint IndContinuousValuation IndValuedTopRingedSpace in
/-- The ind-valued point of `ℚ₂` is an object of `(V)_ind`: on the element of its global sections
given by the constant functions, its valuation compares two elements of `ℚ₂` by their `2`-adic
absolute values. -/
theorem indValuedPoint_padic_vle_iff (x : pt.{0}) (a b : ℚ_[2]) :
    (((indValuedPoint rationals₂ valuation₂ valuation₂_isContinuous).valuation x ⊤ trivial).rel
      rationals₂ (⟨Pi.constRingHom _ ℚ_[2], continuous_pi fun _ => continuous_id⟩ :
        rationals₂ ⟶ (fnPresheaf rationals₂ pt).obj (op ⊤))).vle a b ↔ ‖a‖ ≤ ‖b‖ :=
  Iff.rfl

end AlgebraicGeometry

end
