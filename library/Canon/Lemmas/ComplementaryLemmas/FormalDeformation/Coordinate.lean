import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Continuity
import Canon.RingTheory.FormalGroup.LubinTate

/-!
# Universal deformations and changes of the coordinate

Let `F` be a formal group law over a complete local ring `E`, and suppose that `F` is a universal
deformation of its reduction. Then every formal group law isomorphic to `F` is a universal
deformation of its own reduction. Isomorphic formal group laws have the same height.
-/

noncomputable section

universe u v

open CategoryTheory IsLocalRing FormalGroup

namespace ComplementaryLemmas.FormalDeformation

section Iso

variable {R : Type*} [CommRing R]

/-- Isomorphisms of formal group laws with the same series have the same inverse. -/
theorem inv_eq_of_hom_eq {F G F' G' : FormalGroup R} {e : FormalGroup.Iso F G}
    {e' : FormalGroup.Iso F' G'} (h : e.hom = e'.hom) : e.inv = e'.inv := by
  have hs {p : PowerSeries R} (hp : p.constantCoeff = 0) : PowerSeries.HasSubst p :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hp
  have h1 := congrArg (PowerSeries.subst e.inv) e'.inv_subst_hom
  rw [← h, PowerSeries.subst_comp_subst_apply (hs e.constantCoeff_hom) (hs e.constantCoeff_inv),
    e.hom_subst_inv, PowerSeries.subst_X (hs e.constantCoeff_inv)] at h1
  rw [← h1]
  exact PowerSeries.X_subst _

/-- Isomorphisms out of one formal group law with the same series have the same target. -/
theorem target_eq_of_hom_eq {F G G' : FGL R} (e : F ⟶ G) (e' : F ⟶ G')
    (h : FormalGroup.Iso.hom e = FormalGroup.Iso.hom e') : G = G' := by
  have h1 : G.toFormalGroup = G'.toFormalGroup := by
    let d : G ⟶ G' := Groupoid.inv e ≫ e'
    have hd : FormalGroup.Iso.hom d = PowerSeries.X := by
      change PowerSeries.subst (FormalGroup.Iso.inv e) (FormalGroup.Iso.hom e') = PowerSeries.X
      rw [← h, FormalGroup.Iso.hom_subst_inv]
    have hm := FormalGroup.Iso.map_hom d
    rw [hd, PowerSeries.subst_X (FormalGroup.hasSubst_law _)] at hm
    simp_rw [PowerSeries.subst_X (PowerSeries.HasSubst.X _)] at hm
    exact FormalGroup.ext (hm.trans (congrFun MvPowerSeries.subst_self _))
  obtain ⟨G, _⟩ := G
  obtain ⟨G', _⟩ := G'
  cases h1
  rfl

/-- The series of an isomorphism after a change of the source by an equality. -/
theorem hom_eqToHom_comp {F G H : FGL R} (h : F = G) (u : G ⟶ H) :
    FormalGroup.Iso.hom (eqToHom h ≫ u) = FormalGroup.Iso.hom u := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

end Iso

variable {B : Type v} [CommRing B] [IsLocalRing B]

/-- An isomorphism over the residue field out of the reduction of a formal group law lifts to an
isomorphism out of this law. -/
theorem exists_iso_lift {G' : FGL B} {H : FGL (ResidueField B)}
    (u : (FGL.baseChange (residue B)).obj G' ⟶ H) : ∃ (G : FGL B) (g : G' ⟶ G),
      (FGL.baseChange (residue B)).obj G = H ∧
        PowerSeries.map (residue B) (FormalGroup.Iso.hom g) = FormalGroup.Iso.hom u := by
  let f : PowerSeries B := PowerSeries.mk fun n ↦ if n = 0 then 0 else
    Function.surjInv (residue_surjective (R := B)) (PowerSeries.coeff n (FormalGroup.Iso.hom u))
  have h0 : f.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, if_pos rfl]
  have hf : PowerSeries.map (residue B) f = FormalGroup.Iso.hom u := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with hn
    · rw [hn, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        FormalGroup.Iso.constantCoeff_hom]
    · exact Function.surjInv_eq _ _
  have hu : IsUnit (PowerSeries.coeff 1 f) := by
    refine isUnit_of_map_unit (residue B) _ ?_
    rw [← PowerSeries.coeff_map, hf]
    exact IsUnit.of_mul_eq_one _ (FormalGroup.coeff_one_hom_mul_inv u)
  exact ⟨G'.transport f h0 hu, G'.transportIso f h0 hu, target_eq_of_hom_eq
    ((FGL.baseChange (residue B)).map (G'.transportIso f h0 hu)) u hf, hf⟩

section Universal

variable {k : Type u} [Field k] {Γ Γ' : FGL k} [IsAdicComplete (maximalIdeal B) B]
  {E : Type v} [CommRing E] [IsLocalRing E] [IsAdicComplete (maximalIdeal E) E]

/-- Let `γ : Γ → Γ'` be an isomorphism, and let `e : X → X'` and `g : Y → Y'` be isomorphisms of
deformations of `Γ` with deformations of `Γ'` that lift `γ`. A map that classifies `Y` by `X` also
classifies `Y'` by `X'`. -/
theorem nonempty_hom_baseChange (γ : Γ ⟶ Γ') {X : Def Γ E} {X' : Def Γ' E} {Y : Def Γ B}
    {Y' : Def Γ' B} (hX : X'.i = X.i) (hY : Y'.i = Y.i) (e : X.G ⟶ X'.G)
    (he : PowerSeries.map (residue E) (FormalGroup.Iso.hom e) =
      PowerSeries.map X.i (FormalGroup.Iso.hom γ)) (g : Y.G ⟶ Y'.G)
    (hg : PowerSeries.map (residue B) (FormalGroup.Iso.hom g) =
      PowerSeries.map Y.i (FormalGroup.Iso.hom γ)) (φ : E →+* B) [IsLocalHom φ]
    (h : Nonempty (X.baseChange φ ⟶ Y)) : Nonempty (X'.baseChange φ ⟶ Y') := by
  obtain ⟨s⟩ := h
  have s : Def.StarIso (X.baseChange φ) Y := s
  have hi : (ResidueField.map φ).comp X.i = Y.i := s.i_eq
  refine ⟨(⟨(FGL.baseChange φ).map (Groupoid.inv e) ≫ s.iso ≫ g, ?_, ?_⟩ :
    Def.StarIso (X'.baseChange φ) Y')⟩
  · change (ResidueField.map φ).comp X'.i = Y'.i
    rw [hX, hY, hi]
  · have he' : PowerSeries.map (residue E) (FormalGroup.Iso.inv e) =
        PowerSeries.map X.i (FormalGroup.Iso.inv γ) :=
      inv_eq_of_hom_eq (e := (FGL.baseChange (residue E)).map e) (e' := (FGL.baseChange X.i).map γ)
        he
    have h1 : PowerSeries.map (residue B) (PowerSeries.map φ (FormalGroup.Iso.inv e)) =
        PowerSeries.map Y.i (FormalGroup.Iso.inv γ) := by
      rw [← hi, PowerSeries.map_comp, RingHom.comp_apply, ← he', ← RingHom.comp_apply,
        ← RingHom.comp_apply, ← PowerSeries.map_comp, ← PowerSeries.map_comp,
        ResidueField.map_comp_residue]
    change PowerSeries.map (residue B) (PowerSeries.subst
      (PowerSeries.map φ (FormalGroup.Iso.inv e))
      (PowerSeries.subst (FormalGroup.Iso.hom s.iso) (FormalGroup.Iso.hom g))) = PowerSeries.X
    have h2 : PowerSeries.HasSubst (PowerSeries.map φ (FormalGroup.Iso.inv e)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero'
        (FormalGroup.Iso.constantCoeff_inv ((FGL.baseChange φ).map e))
    have h3 : PowerSeries.map (residue B) (PowerSeries.subst (FormalGroup.Iso.hom s.iso)
        (FormalGroup.Iso.hom g)) = PowerSeries.map (residue B) (FormalGroup.Iso.hom g) := by
      refine (PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero'
        (FormalGroup.Iso.constantCoeff_hom s.iso)) _).trans ?_
      change PowerSeries.subst (PowerSeries.map (residue B) (FormalGroup.Iso.hom s.iso)) _ = _
      rw [s.map_residue, PowerSeries.X_subst]
    refine (PowerSeries.map_subst h2 _).trans ?_
    change PowerSeries.subst (PowerSeries.map (residue B) (PowerSeries.map φ _))
      (PowerSeries.map (residue B) (PowerSeries.subst _ _)) = PowerSeries.X
    rw [h3, hg, h1]
    exact FormalGroup.Iso.hom_subst_inv ((FGL.baseChange Y.i).map γ)

end Universal

/-- If `F` is a universal deformation of its reduction, then so is every formal group law isomorphic
to `F`. -/
theorem isUniversal_of_iso {E : Type u} [CommRing E] [IsLocalRing E]
    [IsAdicComplete (maximalIdeal E) E] {F F' : FGL E} (e : F ⟶ F')
    (hu : (Def.mk F (RingHom.id _) rfl :
      Def ((FGL.baseChange (residue E)).obj F) E).IsUniversal) :
    (Def.mk F' (RingHom.id _) rfl :
      Def ((FGL.baseChange (residue E)).obj F') E).IsUniversal := by
  intro B _ _ _ Y'
  let γ := (FGL.baseChange (residue E)).map e
  obtain ⟨G, g, hG, hg⟩ := exists_iso_lift (G' := Y'.G)
    (eqToHom Y'.reduction.symm ≫ (FGL.baseChange Y'.i).map (Groupoid.inv γ))
  let Y : Def ((FGL.baseChange (residue E)).obj F) B := ⟨G, Y'.i, hG.symm⟩
  replace hg : PowerSeries.map (residue B) (FormalGroup.Iso.hom g) =
      PowerSeries.map Y'.i (FormalGroup.Iso.inv γ) := hg.trans (hom_eqToHom_comp _ _)
  have hg' : PowerSeries.map (residue B) (FormalGroup.Iso.inv g) =
      PowerSeries.map Y'.i (FormalGroup.Iso.hom γ) :=
    inv_eq_of_hom_eq (e := (FGL.baseChange (residue B)).map g)
      (e' := (FGL.baseChange Y'.i).map (Groupoid.inv γ)) hg
  have hid (f : PowerSeries (ResidueField E)) : PowerSeries.map (RingHom.id _) f = f :=
    congrFun PowerSeries.map_id f
  exact (existsUnique_congr fun φ ↦ exists_congr fun (_ : IsLocalHom φ) ↦
    ⟨nonempty_hom_baseChange γ rfl rfl e (hid _).symm (Groupoid.inv g) hg' φ,
      nonempty_hom_baseChange (Groupoid.inv γ) rfl rfl (Groupoid.inv e) (hid _).symm g hg φ⟩).1
    (hu B Y)

section Height

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- The series of an isomorphism is the coordinate times an invertible series. -/
theorem exists_hom_eq_X_mul (e : FormalGroup.Iso F G) :
    ∃ a : PowerSeries R, IsUnit a ∧ e.hom = PowerSeries.X * a := by
  obtain ⟨a, ha⟩ := PowerSeries.X_dvd_iff.2 e.constantCoeff_hom
  refine ⟨a, ?_, ha⟩
  have h1 := FormalGroup.coeff_one_hom_mul_inv e
  rw [ha, PowerSeries.coeff_succ_X_mul] at h1
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact IsUnit.of_mul_eq_one _ h1

/-- An isomorphism commutes with the `n`-series. -/
theorem subst_nSeries (e : FormalGroup.Iso F G) (n : ℕ) :
    PowerSeries.subst (F.nSeries n) e.hom = PowerSeries.subst e.hom (G.nSeries n) := by
  let α := FormalGroup.homOfIso e
  have h1 : FormalGroup.homPoint α Unit (n • FormalGroup.pointOfHom (FormalGroup.Hom.id F)) =
      n • FormalGroup.pointOfHom α := by
    rw [map_nsmul]
    exact congrArg (n • ·) (Subtype.ext (PowerSeries.X_subst _))
  have h2 := FormalGroup.evalPoint_nsmul_id G n (FormalGroup.pointOfHom α)
  rw [FormalGroup.nSeries_eq, FormalGroup.nSeries_eq]
  exact congrArg Subtype.val (h1.trans h2.symm)

/-- Isomorphic formal group laws have the same height. -/
theorem hasHeight_of_iso {p : ℕ} [Fact p.Prime] [CharP R p] {n : ℕ} (e : FormalGroup.Iso F G)
    (h : F.HasHeight p n) : G.HasHeight p n := by
  obtain ⟨u, hu⟩ := FormalGroup.exists_nSeries_eq_mul h
  obtain ⟨a, ha, ha'⟩ := exists_hom_eq_X_mul e
  obtain ⟨b, hb, hb'⟩ := exists_hom_eq_X_mul e.symm
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_inv
  have hF : PowerSeries.HasSubst (F.nSeries p) := by
    rw [FormalGroup.nSeries_eq]
    exact (p • FormalGroup.pointOfHom (FormalGroup.Hom.id F)).2
  have hunit {f g : PowerSeries R} (hg : PowerSeries.HasSubst g) (hf : IsUnit f) :
      IsUnit (PowerSeries.subst g f) := by
    rw [← PowerSeries.coe_substAlgHom hg]
    exact hf.map _
  have h1 : G.nSeries p = PowerSeries.subst e.inv (PowerSeries.subst (F.nSeries p) e.hom) := by
    rw [subst_nSeries, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' e.constantCoeff_hom) hs, e.hom_subst_inv]
    exact (PowerSeries.X_subst _).symm
  have h2 : ∃ w, IsUnit w ∧ G.nSeries p = PowerSeries.X ^ p ^ n * w := by
    refine ⟨b ^ p ^ n * PowerSeries.subst e.inv ((u : PowerSeries R) *
      PowerSeries.subst (F.nSeries p) a),
      (hb.pow _).mul (hunit hs (u.isUnit.mul (hunit hF ha))), ?_⟩
    rw [h1, ha', PowerSeries.subst_mul hF, PowerSeries.subst_X hF]
    nth_rw 1 [hu]
    rw [mul_assoc, PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs]
    change e.symm.hom ^ _ * _ = _
    rw [hb', mul_pow, mul_assoc]
  obtain ⟨w, hw, hG⟩ := h2
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_neg (not_le.2 hk)]
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.isUnit_iff_constantCoeff.1 hw

end Height

end ComplementaryLemmas.FormalDeformation
