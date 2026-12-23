import Canon.RingTheory.FormalGroup.LubinTate
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.IsomorphismClasses

noncomputable section

universe u v

open CategoryTheory IsLocalRing

namespace CategoryTheory.Groupoid

variable (C : Type u) [Groupoid.{v} C]

/-- `π₀ C` of a groupoid `C`: `π₀` of its classifying space, i.e. the type of isomorphism
classes of objects of `C`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3, unnumbered.
Catalogue: ht-not-0-and-1-of-a-groupoid-via-its-classifying-space. -/
abbrev Pi0 : Type u :=
  _root_.Quotient (isIsomorphicSetoid C)

variable {C}

/-- The class `[X] ∈ π₀ C` of an object `X` of a groupoid `C`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3, unnumbered.
Catalogue: ht-not-0-and-1-of-a-groupoid-via-its-classifying-space. -/
abbrev Pi0.mk (X : C) : Pi0 C :=
  _root_.Quotient.mk _ X

/-- `π₁(C, X)` of a groupoid `C` at an object `X`: `π₁` of its classifying space at the vertex
`X`, that is, the group of automorphisms `X ⟶ X`. Its multiplication is `a * b = a ≫ b`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3, unnumbered.
Catalogue: ht-not-0-and-1-of-a-groupoid-via-its-classifying-space. -/
def Pi1 (X : C) : Type v :=
  X ⟶ X

/-- The group structure on `π₁(C, X)`: `1 = 𝟙 X`, `a * b = a ≫ b`, `a⁻¹ = Groupoid.inv a`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3, unnumbered.
Catalogue: ht-not-0-and-1-of-a-groupoid-via-its-classifying-space. -/
instance Pi1.instGroup (X : C) : Group (Pi1 X) :=
  vertexGroup X

end CategoryTheory.Groupoid

namespace FormalGroup

variable {k : Type u} [Field k] {Γ : FGL k}

/-- `Y` is a translate of the deformation `X = (G, i)` by `γ ∈ Aut(Γ)`, i.e. a lift of the path
`i_* γ` of `fgl(B/m)` starting at `X`. This means `Y` lies in the same fibre `Def_Γ(B)_i`, and
some isomorphism `g : G → G_Y` over `B` reduces to `i_* γ`: `π_* g = i_* γ` as power series
over `B/m`.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 6, unnumbered (after Theorem 4.4).
Catalogue: ht-con-action-of-aut-on-e-k. -/
def Def.IsAutTranslate {B : Type v} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (γ : Aut Γ) (X Y : Def Γ B) : Prop :=
  Y.i = X.i ∧ ∃ g : X.G ⟶ Y.G, PowerSeries.map (residue B) (FormalGroup.Iso.hom g) =
    PowerSeries.map X.i (FormalGroup.Iso.hom γ.hom)

section Translate

variable {B : Type v} [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]

/-- A coefficientwise lift `f ∈ B⟦x⟧` of `i_* γ ∈ (B/m)⟦x⟧` with `f(0) = 0`, for a deformation
`X = (G, i)` and `γ ∈ Aut(Γ)`: each coefficient of `i_* γ` is lifted along `B → B/m`.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 6, unnumbered (after Theorem 4.4).
Catalogue: ht-con-action-of-aut-on-e-k. -/
def Def.liftSeries (γ : Aut Γ) (X : Def Γ B) : PowerSeries B :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else Function.surjInv (residue_surjective (R := B))
    (PowerSeries.coeff n (PowerSeries.map X.i (Iso.hom γ.hom)))

/-- The linear coefficient of `g(f(x))` is `g'(0) f'(0)` when `f(0) = 0`. -/
private theorem coeff_one_subst {R : Type*} [CommRing R] (g f : PowerSeries R)
    (hf : f.constantCoeff = 0) :
    PowerSeries.coeff 1 (g.subst f) = PowerSeries.coeff 1 g * PowerSeries.coeff 1 f := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hf),
    finsum_eq_single _ 1]
  · rw [pow_one, smul_eq_mul]
  · intro d hd
    rcases d with _ | _ | d
    · rw [pow_zero, PowerSeries.coeff_one, if_neg one_ne_zero, smul_zero]
    · exact absurd rfl hd
    · have h : PowerSeries.X ^ (d + 2) ∣ f ^ (d + 2) :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hf) _
      rw [PowerSeries.X_pow_dvd_iff] at h
      rw [h 1 (by omega), smul_zero]

/-- The linear coefficient of an isomorphism of formal group laws is a unit. -/
private theorem Iso.isUnit_coeff_one_hom {R : Type*} [CommRing R] {F G : FormalGroup R}
    (e : Iso F G) : IsUnit (PowerSeries.coeff 1 e.hom) := by
  have h := congrArg (PowerSeries.coeff 1) e.inv_subst_hom
  rw [coeff_one_subst _ _ e.constantCoeff_hom, PowerSeries.coeff_one_X] at h
  exact ⟨⟨_, _, (mul_comm _ _).trans h, h⟩, rfl⟩

/-- An isomorphism of formal group laws with series `x` is an equality. -/
private theorem FGL.eq_of_iso_hom_eq_X {R : Type*} [CommRing R] {F G : FGL R} (e : F ⟶ G)
    (h : Iso.hom e = PowerSeries.X) : F = G := by
  have hm := e.map_hom
  rw [h, PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero F.toFormalGroup.zero_constantCoeff)] at hm
  simp_rw [PowerSeries.subst_X (PowerSeries.HasSubst.X _)] at hm
  have hFG : F.toFormalGroup = G.toFormalGroup :=
    FormalGroup.ext (hm.trans (congrFun MvPowerSeries.subst_self _))
  obtain ⟨F, _⟩ := F
  obtain ⟨G, _⟩ := G
  cases hFG
  rfl

/-- Two isomorphisms out of the same formal group law with the same series have the same
target. -/
private theorem FGL.eq_of_iso_hom_eq {R : Type*} [CommRing R] {F H₁ H₂ : FGL R} (e₁ : F ⟶ H₁)
    (e₂ : F ⟶ H₂) (h : Iso.hom e₁ = Iso.hom e₂) : H₁ = H₂ := by
  refine FGL.eq_of_iso_hom_eq_X (Groupoid.inv e₁ ≫ e₂) ?_
  change PowerSeries.subst (Iso.inv e₁) (Iso.hom e₂) = PowerSeries.X
  rw [← h, e₁.hom_subst_inv]

/-- `eqToHom` in `fgl(R)` has series `x`. -/
private theorem FGL.iso_hom_eqToHom {R : Type*} [CommRing R] {F G : FGL R} (h : F = G) :
    Iso.hom (eqToHom h) = PowerSeries.X := by
  subst h
  rfl

/-- The lift of `i_* γ` has constant term `0`. -/
private theorem Def.constantCoeff_liftSeries (γ : Aut Γ) (X : Def Γ B) :
    (Def.liftSeries γ X).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Def.liftSeries, PowerSeries.coeff_mk,
    if_pos rfl]

/-- The lift reduces to `i_* γ`. -/
private theorem Def.map_liftSeries (γ : Aut Γ) (X : Def Γ B) :
    PowerSeries.map (residue B) (Def.liftSeries γ X) =
      PowerSeries.map X.i (Iso.hom γ.hom) := by
  ext n
  rw [PowerSeries.coeff_map, Def.liftSeries, PowerSeries.coeff_mk]
  split_ifs with hn
  · rw [hn, map_zero, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      γ.hom.constantCoeff_hom, map_zero]
  · exact Function.surjInv_eq _ _

/-- The lift of `i_* γ` has a unit linear coefficient. -/
private theorem Def.isUnit_liftSeries (γ : Aut Γ) (X : Def Γ B) :
    IsUnit (PowerSeries.coeff 1 (Def.liftSeries γ X)) := by
  refine isUnit_of_map_unit (residue B) _ ?_
  rw [← PowerSeries.coeff_map, Def.map_liftSeries, PowerSeries.coeff_map]
  exact (Iso.isUnit_coeff_one_hom γ.hom).map X.i

/-- The translate of the deformation `X = (G, i)` by `γ ∈ Aut(Γ)`: `G` transported along the lift
`f` of `i_* γ`, over the same `i`, so that `f : G → f G (f⁻¹, f⁻¹)` reduces to `i_* γ`. This is
the endpoint of a lift of the path `i_* γ` of `fgl(B/m)` starting at `X`.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 6, unnumbered (after Theorem 4.4).
Catalogue: ht-con-action-of-aut-on-e-k. -/
def Def.translate (γ : Aut Γ) (X : Def Γ B) : Def Γ B where
  G := X.G.transport (X.liftSeries γ) (Def.constantCoeff_liftSeries γ X)
    (Def.isUnit_liftSeries γ X)
  i := X.i
  reduction := by
    refine FGL.eq_of_iso_hom_eq ((FGL.baseChange X.i).map γ.hom) (eqToHom X.reduction ≫
      (FGL.baseChange (residue B)).map (X.G.transportIso (X.liftSeries γ)
        (Def.constantCoeff_liftSeries γ X) (Def.isUnit_liftSeries γ X))) ?_
    change PowerSeries.map X.i (Iso.hom γ.hom) = PowerSeries.subst (Iso.hom (eqToHom X.reduction))
      (PowerSeries.map (residue B) (X.liftSeries γ))
    rw [FGL.iso_hom_eqToHom, PowerSeries.X_subst, Def.map_liftSeries]

end Translate

/-- The action of `γ ∈ Aut(Γ) = π₁(fgl(k), Γ)` on `π₀ Def_Γ(B)`, for a complete local ring `B`:
`γ̃[X]` is the class of the translate of a representative of `[X]` by `γ` (covering-space
monodromy). With Mathlib's `Aut` multiplication this is a left action, natural in `B`.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 6, unnumbered (after Theorem 4.4).
Catalogue: ht-con-action-of-aut-on-e-k. -/
def Def.autAct (B : Type v) [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    (γ : Aut Γ) (q : Groupoid.Pi0 (Def Γ B)) : Groupoid.Pi0 (Def Γ B) :=
  Groupoid.Pi0.mk (q.out.translate γ)

/-- The action of `γ ∈ Aut(Γ)` on `E(k, Γ)`, induced by the action on the functor
`π₀ Def_Γ(-)` that `E(k, Γ)` represents: `ψ_γ : E(k, Γ) → E(k, Γ)` is the classifying map of
`γ̃[(F, i)]`, for `(F, i)` the universal deformation.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 6, unnumbered (after Theorem 4.4).
Catalogue: ht-con-action-of-aut-on-e-k. -/
abbrev UniversalDeformation.ringAction (U : UniversalDeformation.{u, v} Γ) (γ : Aut Γ) :
    U.E →+* U.E :=
  U.lift (_root_.Quotient.out (Def.autAct U.E γ (Groupoid.Pi0.mk U.toDef)))

end FormalGroup
