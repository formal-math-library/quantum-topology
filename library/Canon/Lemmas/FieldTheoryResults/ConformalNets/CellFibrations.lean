/-
The fibrations of the cells of the 3-category of conformal nets.
-/
import Canon.Lemmas.ConformalNet.Coercions
import Canon.FieldTheoryResults.ConformalNets.Basic
import Canon.Lemmas.ConformalNet.Reverse

/-!
# Sources and targets of defects and of sectors lift isomorphisms

A defect is carried along isomorphisms of its two nets by composing its maps out of white and
black intervals with their inverses. A sector is carried along isomorphisms of its two defects
over one pair of isomorphisms of nets by composing its actions with their inverses. So the
functors to pairs of nets and to pairs of parallel defects lift isomorphisms.

## Main results

* `FieldTheoryResults.ConformalNets.exists_lift_defect`: the source and target of defects form a fibration.
* `FieldTheoryResults.ConformalNets.exists_lift_sector`: so do the upper and lower defects of sectors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A A' B B' : Net}

/-- An oriented map stays one after a normal homomorphism. -/
theorem isOrientedHom_comp_hom {L M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ)
    (σ : NormalStarAlgHom L.alg M.alg) :
    IsOrientedHom p (φ ∘ₗ σ.toLinear) where
  map_one := (congrArg φ (map_one σ.toStarAlgHom)).trans hφ.map_one
  map_star x := (congrArg φ (map_star σ.toStarAlgHom x)).trans (hφ.map_star _)
  map_mul hp x y := (congrArg φ (map_mul σ.toStarAlgHom x y)).trans (hφ.map_mul hp _ _)
  map_mul_rev hp x y := (congrArg φ (map_mul σ.toStarAlgHom x y)).trans (hφ.map_mul_rev hp _ _)
  normal := hφ.normal.comp σ

/-- An extension to a double is carried along an isomorphism of nets. -/
theorem extendsToDouble_comp_netIso (α : NetIso A' A) {J D : Interval} {M : VonNeumannAlgCat.{0}}
    {j : (A.alg J).Elements → M.Elements} {σ τ : Interval.Emb J D}
    (h : A.ExtendsToDouble M j σ τ) :
    A'.ExtendsToDouble M (fun x => j (α.hom J x)) σ τ := by
  obtain ⟨S, Φ, hΦ, hl, hr⟩ := h
  refine ⟨S, Φ.comp (α.hom D).toStarAlgHom, hΦ.comp (α.hom D), fun x => ?_, fun x => ?_⟩
  · exact (congrArg Φ (α.natural σ x)).trans (hl _)
  · exact (congrArg Φ (α.natural τ x)).trans (hr _)

/-- A bicoloured net carried along isomorphisms of its two nets. -/
def transportNet (α : NetIso A' A) (β : NetIso B' B) (D : BicolouredNet A B) :
    BicolouredNet A' B' where
  alg := D.alg
  map := D.map
  white {K _} g := D.white g ∘ₗ (α.hom K).toLinear
  black {K _} g := D.black g ∘ₗ (β.hom K).toLinear
  map_oriented := D.map_oriented
  white_oriented g := isOrientedHom_comp_hom (D.white_oriented g) _
  black_oriented g := isOrientedHom_comp_hom (D.black_oriented g) _
  map_injective := D.map_injective
  map_id := D.map_id
  map_comp := D.map_comp
  white_comp g f x := by
    show D.white (g.comp f) (α.hom _ x) = D.white g (α.hom _ (A'.map f x))
    rw [α.natural, D.white_comp]
  black_comp g f x := by
    show D.black (g.comp f) (β.hom _ x) = D.black g (β.hom _ (B'.map f x))
    rw [β.natural, D.black_comp]
  map_white f g x := D.map_white f g _
  map_black f g x := D.map_black f g _

/-- A transported defect is a defect. -/
theorem isDefect_transportNet (α : NetIso A' A) (β : NetIso B' B) {D : BicolouredNet A B}
    (hD : D.IsDefect) : (transportNet α β D).IsDefect where
  locality_white f g h x _ := hD.locality_white f g h x _
  locality_black f g h x _ := hD.locality_black f g h x _
  locality_white_white f g h _ _ := hD.locality_white_white f g h _ _
  locality_black_black f g h _ _ := hD.locality_black_black f g h _ _
  locality_white_black f g _ _ := hD.locality_white_black f g _ _
  additivity f g h := hD.additivity f g h
  additivity_white {_ K L} f g h :=
    (congrArg (fun s => (D.alg K).alg.IsGeneratedBy (Set.range (fun x => (D.map f x).1) ∪ s))
      ((α.bijective L).2.range_comp fun y => (D.white g y).1)).mpr (hD.additivity_white f g h)
  additivity_black {_ K L} f g h :=
    (congrArg (fun s => (D.alg K).alg.IsGeneratedBy (Set.range (fun x => (D.map f x).1) ∪ s))
      ((β.bijective L).2.range_comp fun y => (D.black g y).1)).mpr (hD.additivity_black f g h)
  vacuumSectorLo I _ h h' hp := extendsToDouble_comp_netIso α (hD.vacuumSectorLo I h h' hp)
  vacuumSectorHi I _ h h' hp := extendsToDouble_comp_netIso β (hD.vacuumSectorHi I h h' hp)

/-- The inverse of an isomorphism of finite nets undoes it on every interval. -/
theorem netIso_inv_apply {a b : FiniteNet} (φ : a ≅ b) (K : Interval)
    (x : (a.net.alg K).Elements) : NetIso.hom φ.inv K (NetIso.hom φ.hom K x) = x :=
  congrArg (fun f : NetIso a.net a.net => f.hom K x) φ.hom_inv_id

/-- The inverse of an isomorphism of defects undoes it on every bicoloured interval. -/
theorem defectIso_inv_apply {X Y : DefectObj} (φ : X ≅ Y) (I : BiInterval)
    (x : (X.defect.net.alg I).Elements) :
    (DefectHom.iso φ.inv).hom I ((DefectHom.iso φ.hom).hom I x) = x :=
  congrArg (fun f : DefectHom X X => f.iso.hom I x) φ.hom_inv_id

/-- **Source and target of defects lift isomorphisms.** A defect and isomorphisms of its nets
with two others give a defect between these and an isomorphism over the given ones. -/
theorem exists_lift_defect (X : DefectObj) {a b : FiniteNet}
    (φ : DefectObj.srcFunctor.obj X ≅ a) (ψ : DefectObj.tgtFunctor.obj X ≅ b) :
    ∃ (Y : DefectObj) (e : X ≅ Y) (ha : DefectObj.srcFunctor.obj Y = a)
      (hb : DefectObj.tgtFunctor.obj Y = b),
      DefectObj.srcFunctor.map e.hom ≫ eqToHom ha = φ.hom ∧
        DefectObj.tgtFunctor.map e.hom ≫ eqToHom hb = ψ.hom := by
  let Y : DefectObj := ⟨a, b, transportNet φ.inv ψ.inv X.defect.net,
    isDefect_transportNet φ.inv ψ.inv X.defect.isDefect, X.defect.separable⟩
  let δ : DefectIsoOver φ.hom ψ.hom X.defect.net Y.defect.net :=
    ⟨fun I => NormalStarAlgHom.id (X.defect.net.alg I).alg, fun _ => Function.bijective_id,
      fun _ _ => rfl, fun g x => congrArg (X.defect.net.white g) (netIso_inv_apply φ _ x).symm,
      fun g x => congrArg (X.defect.net.black g) (netIso_inv_apply ψ _ x).symm⟩
  let f : X ⟶ Y := ⟨φ.hom, ψ.hom, δ⟩
  exact ⟨Y, asIso f, rfl, rfl, Category.comp_id _, Category.comp_id _⟩

/-- A sector carried along isomorphisms of its two defects over one pair of isomorphisms of
nets. -/
def transportSector {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'} {α α' : NetIso A' A}
    {β β' : NetIso B' B} (hα : α' = α) (hβ : β' = β) (δ : DefectIsoOver α β D' D)
    (ε : DefectIsoOver α' β' E' E) (H : Sector D E) : Sector D' E' where
  space := H.space
  white J h := (H.white J h).comp (α.hom J).toStarAlgHom
  black J h := (H.black J h).comp (β.hom J).toStarAlgHom
  upper I h := (H.upper I h).comp (δ.hom I).toStarAlgHom
  lower I h := (H.lower I h).comp (ε.hom I).toStarAlgHom
  white_normal J h := (H.white_normal J h).comp (α.hom J)
  black_normal J h := (H.black_normal J h).comp (β.hom J)
  upper_normal I h := (H.upper_normal I h).comp (δ.hom I)
  lower_normal I h := (H.lower_normal I h).comp (ε.hom I)
  white_incl hJ hK h₁ h₂ x :=
    (congrArg (H.white _ hK) (α.natural _ x)).trans (H.white_incl hJ hK h₁ h₂ _)
  black_incl hJ hK h₁ h₂ x :=
    (congrArg (H.black _ hK) (β.natural _ x)).trans (H.black_incl hJ hK h₁ h₂ _)
  upper_incl hI hK h₁ h₂ x :=
    (congrArg (H.upper _ hK) (δ.natural _ x)).trans (H.upper_incl hI hK h₁ h₂ _)
  lower_incl hI hK h₁ h₂ x :=
    (congrArg (H.lower _ hK) (ε.natural _ x)).trans (H.lower_incl hI hK h₁ h₂ _)
  upper_white hJ hI h x :=
    (congrArg (H.upper _ hI) (δ.natural_white _ x)).trans (H.upper_white hJ hI h _)
  upper_black hJ hI h x :=
    (congrArg (H.upper _ hI) (δ.natural_black _ x)).trans (H.upper_black hJ hI h _)
  lower_white hJ hI h x := by
    subst hα
    exact (congrArg (H.lower _ hI) (ε.natural_white _ x)).trans (H.lower_white hJ hI h _)
  lower_black hJ hI h x := by
    subst hβ
    exact (congrArg (H.lower _ hI) (ε.natural_black _ x)).trans (H.lower_black hJ hI h _)
  white_white_comm hJ hK h x y := H.white_white_comm hJ hK h _ _
  black_black_comm hJ hK h x y := H.black_black_comm hJ hK h _ _
  white_black_comm hJ hK x y := H.white_black_comm hJ hK _ _
  white_upper_comm hJ hI h x y := H.white_upper_comm hJ hI h _ _
  black_upper_comm hJ hI h x y := H.black_upper_comm hJ hI h _ _
  white_lower_comm hJ hI h x y := H.white_lower_comm hJ hI h _ _
  black_lower_comm hJ hI h x y := H.black_lower_comm hJ hI h _ _
  upper_lower_comm hI hK h₁ h₂ x y := H.upper_lower_comm hI hK h₁ h₂ _ _

/-- **Upper and lower defects of sectors lift isomorphisms.** A sector and isomorphisms of its
two defects over the same isomorphisms of nets give a sector between the new defects and an
isomorphism over the given ones. -/
theorem exists_lift_sector (H : SectorObj) {D E : DefectObj}
    (φ : SectorObj.upperFunctor.obj H ≅ D) (ψ : SectorObj.lowerFunctor.obj H ≅ E)
    (hs : ∃ h : D.src = E.src, DefectObj.srcFunctor.map φ.hom ≫ eqToHom h =
      DefectObj.srcFunctor.map ψ.hom)
    (ht : ∃ h : D.tgt = E.tgt, DefectObj.tgtFunctor.map φ.hom ≫ eqToHom h =
      DefectObj.tgtFunctor.map ψ.hom) :
    ∃ (K : SectorObj) (e : H ≅ K) (hu : SectorObj.upperFunctor.obj K = D)
      (hl : SectorObj.lowerFunctor.obj K = E),
      SectorObj.upperFunctor.map e.hom ≫ eqToHom hu = φ.hom ∧
        SectorObj.lowerFunctor.map e.hom ≫ eqToHom hl = ψ.hom := by
  obtain ⟨a, b, d⟩ := D
  obtain ⟨a', b', d'⟩ := E
  obtain ⟨h₁, hs⟩ := hs
  obtain ⟨h₂, ht⟩ := ht
  obtain rfl : a = a' := h₁
  obtain rfl : b = b' := h₂
  have hs' : φ.hom.src = ψ.hom.src := (Category.comp_id _).symm.trans hs
  have ht' : φ.hom.tgt = ψ.hom.tgt := (Category.comp_id _).symm.trans ht
  have es : ψ.inv.src = φ.inv.src := by
    have h := congrArg Iso.inv (Iso.ext
      (α := (DefectObj.srcFunctor.mapIso φ : H.src ≅ a))
      (β := (DefectObj.srcFunctor.mapIso ψ : H.src ≅ a)) hs')
    exact h.symm
  have et : ψ.inv.tgt = φ.inv.tgt := by
    have h := congrArg Iso.inv (Iso.ext
      (α := (DefectObj.tgtFunctor.mapIso φ : H.tgt ≅ b))
      (β := (DefectObj.tgtFunctor.mapIso ψ : H.tgt ≅ b)) ht')
    exact h.symm
  let K : SectorObj := ⟨a, b, d, d',
    transportSector es et φ.inv.iso ψ.inv.iso H.sector.sector, H.sector.separable⟩
  let f : H ⟶ K :=
    { src := φ.hom.src
      tgt := φ.hom.tgt
      upper := φ.hom.iso
      lower := ⟨ψ.hom.iso.hom, ψ.hom.iso.bijective, ψ.hom.iso.natural,
        fun g x => (ψ.hom.iso.natural_white g x).trans (by rw [hs']; rfl),
        fun g x => (ψ.hom.iso.natural_black g x).trans (by rw [ht']; rfl)⟩
      toCLM := ContinuousLinearMap.id ℂ _
      comm_white := fun J h x => congrArg (H.sector.sector.white J h)
        (netIso_inv_apply (DefectObj.srcFunctor.mapIso φ) J x).symm
      comm_black := fun J h x => congrArg (H.sector.sector.black J h)
        (netIso_inv_apply (DefectObj.tgtFunctor.mapIso φ) J x).symm
      comm_upper := fun I h x => congrArg (H.sector.sector.upper I h)
        (defectIso_inv_apply φ I x).symm
      comm_lower := fun I h x => congrArg (H.sector.sector.lower I h)
        (defectIso_inv_apply ψ I x).symm }
  let g : K ⟶ H :=
    { src := φ.inv.src
      tgt := φ.inv.tgt
      upper := φ.inv.iso
      lower := ⟨ψ.inv.iso.hom, ψ.inv.iso.bijective, ψ.inv.iso.natural,
        fun g x => (ψ.inv.iso.natural_white g x).trans (by rw [es]; rfl),
        fun g x => (ψ.inv.iso.natural_black g x).trans (by rw [et]; rfl)⟩
      toCLM := ContinuousLinearMap.id ℂ _
      comm_white := fun _ _ _ => rfl
      comm_black := fun _ _ _ => rfl
      comm_upper := fun _ _ _ => rfl
      comm_lower := fun _ _ _ => rfl }
  let e : H ≅ K :=
    { hom := f
      inv := g
      hom_inv_id := SectorHom.ext (congrArg DefectHom.src φ.hom_inv_id :)
        (congrArg DefectHom.tgt φ.hom_inv_id :) (defectIso_inv_apply φ)
        (defectIso_inv_apply ψ) rfl
      inv_hom_id := SectorHom.ext (congrArg DefectHom.src φ.inv_hom_id :)
        (congrArg DefectHom.tgt φ.inv_hom_id :) (defectIso_inv_apply φ.symm)
        (defectIso_inv_apply ψ.symm) rfl }
  exact ⟨K, e, rfl, rfl, (Category.comp_id _).trans rfl,
    (Category.comp_id _).trans (DefectHom.ext hs' ht' fun _ _ => rfl)⟩

end FieldTheoryResults.ConformalNets

end
