/-
The equations on objects of the cells of a pseudomonoid of linear categories.
-/
import Canon.Lemmas.DelignePseudomonoid.Calculus
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory

/-!
# The equations on objects of the cells of a pseudomonoid

For cells `α`, `l`, `r`, `c` on an object of `LinCat^ss_k`, the equations of a braided pseudomonoid
give the pentagon, triangle and hexagon equations for the isomorphisms `assocObj`, `leftUnitObj`,
`rightUnitObj` and `braidObj`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k}
  (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)
  (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
  (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
  (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
  (c : m ≅ V.symmetric.braiding.bApp A A ≫ m)

/-- The component of an associator cell at a pure tensor, through its isomorphism on objects. -/
theorem appIso_assoc_eq (x y z : A) :
    appIso α (V.box.pure (V.box.pure x y) z) =
      m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫ V.assocObj m α x y z ≪≫
        (m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
          V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm := by
  ext
  simp [assocObj]

/-- The component of a left unitor cell at a pure tensor, through its isomorphism on objects. -/
theorem appIso_leftUnit_eq (x : A) :
    appIso l (V.box.pure V.unitObj x) =
      m.functor.mapIso (V.box.mapPure e (𝟙 A) V.unitObj x) ≪≫ V.leftUnitObj m e l x ≪≫
        (V.leftPure x).symm := by
  ext
  simp [leftUnitObj]

/-- The component of a right unitor cell at a pure tensor, through its isomorphism on objects. -/
theorem appIso_rightUnit_eq (x : A) :
    appIso r (V.box.pure x V.unitObj) =
      m.functor.mapIso (V.box.mapPure (𝟙 A) e x V.unitObj) ≪≫ V.rightUnitObj m e r x ≪≫
        (V.rightPure x).symm := by
  ext
  simp [rightUnitObj]

/-- The component of a braiding cell at a pure tensor, through its isomorphism on objects. -/
theorem appIso_braid_eq (x y : A) :
    appIso c (V.box.pure x y) =
      V.braidObj m c x y ≪≫ (m.functor.mapIso (V.braidPure x y)).symm := by
  ext
  simp [braidObj]

/-- The component at a pure tensor of the associator cell read through the inverse of the
associativity equivalence, through the isomorphism on objects of the associator cell. -/
theorem appIso_assocInv_eq (x y z : A) :
    appIso (Pseudomonoid.assocInv m α) (V.box.pure x (V.box.pure y z)) =
      m.functor.mapIso (V.box.mapPure (𝟙 A) m x (V.box.pure y z)) ≪≫
        (V.assocObj m α x y z).symm ≪≫
        (m.functor.mapIso ((V.monoidal.tensorHom m (𝟙 A)).functor.mapIso
            (V.box.assocInvPure (V.assocPure x y z)) ≪≫
          V.box.mapPure m (𝟙 A) (V.box.pure x y) z)).symm :=
  V.appIso_assocInv_pure α (V.appIso_assoc_eq m α x y z)

variable {m e α l r c}

/-- The pentagon law gives the pentagon equation on objects. -/
theorem pentagon_assocObj (h : Pseudomonoid.PentagonLaw V.monoidal.pentagonator m α)
    (x y z t : A) :
    m.functor.mapIso (V.pureIso (V.assocObj m α x y z) (Iso.refl t)) ≪≫
        V.assocObj m α x (V.mulObj m y z) t ≪≫
          m.functor.mapIso (V.pureIso (Iso.refl x) (V.assocObj m α y z t)) =
      V.assocObj m α (V.mulObj m x y) z t ≪≫ V.assocObj m α x y (V.mulObj m z t) := by
  unfold Pseudomonoid.PentagonLaw at h
  have h' := congrArg
    (fun η => NatTrans.app η (V.box.pure (V.box.pure (V.box.pure x y) z) t)) h
  clear h
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, app_comp,
    app_whiskerLeft, app_whiskerRight, app_associator_hom, app_id,
    categoryStruct_comp_functor, Functor.comp_obj,
    Functor.comp_map, Category.comp_id, Category.id_comp, Functor.map_id,
    Category.assoc] at h'
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom] at h'
  replace h' := Iso.ext h'
  simp only [appIso_symm, appIso_associator] at h'
  let ea := V.box.mapPure (V.monoidal.assocApp A A A) (𝟙 A) (V.box.pure (V.box.pure x y) z) t ≪≫
    V.pureIso (V.assocPure x y z) (Iso.refl t)
  let ez := V.assocPure (V.box.pure x y) z t
  rw [appIso_tensorRightIso₂₃_pure, appIso_pentagonator_pure,
    appIso_of_iso α ((V.monoidal.tensorHom (V.monoidal.tensorHom (𝟙 A) m) (𝟙 A)).functor.mapIso
        ea ≪≫
      V.box.mapPure (V.monoidal.tensorHom (𝟙 A) m) (𝟙 A) (V.box.pure x (V.box.pure y z)) t ≪≫
      V.pureIso (V.box.mapPure (𝟙 A) m x (V.box.pure y z)) (Iso.refl t)),
    appIso_of_iso (V.monoidal.assocNat (𝟙 A) m (𝟙 A)) ea,
    appIso_of_iso (V.monoidal.tensorLeftIso₂₃ A α)
      ((V.monoidal.assocApp A (V.monoidal.tensorObj A A) A).functor.mapIso ea ≪≫
        V.assocPure x (V.box.pure y z) t),
    appIso_of_iso α
      (V.box.mapPure (V.monoidal.tensorHom m (𝟙 A)) (𝟙 A) (V.box.pure (V.box.pure x y) z) t ≪≫
        V.pureIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) (Iso.refl t)),
    appIso_of_iso (V.monoidal.tensorInterchange₂ m m) ez,
    appIso_of_iso α ((V.monoidal.tensorHom (V.monoidal.tensorHom (𝟙 A) (𝟙 A)) m).functor.mapIso
        ez ≪≫
      V.box.mapPure (V.monoidal.tensorHom (𝟙 A) (𝟙 A)) m (V.box.pure x y) (V.box.pure z t) ≪≫
      V.pureIso (V.box.mapPure (𝟙 A) (𝟙 A) x y) (Iso.refl _)),
    appIso_of_iso (V.monoidal.assocNat (𝟙 A) (𝟙 A) m) ez] at h'
  simp only [appIso_assocNat_pure, appIso_tensorLeftIso₂₃_pure, appIso_tensorInterchange₂_pure,
    V.appIso_assoc_eq, ea, ez,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj] at h'
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl] at h'
  simp only [categoryStruct_id_functor, Functor.id_obj,
    Functor.comp_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.symm_self_id_assoc, Iso.trans_refl] at h'
  have h₁ : ∀ {a b d : A} (f : a ≅ b) (g : b ≅ d),
      m.functor.mapIso (V.pureIso (f ≪≫ g) (Iso.refl t)) =
        m.functor.mapIso (V.pureIso f (Iso.refl t)) ≪≫
          m.functor.mapIso (V.pureIso g (Iso.refl t)) := fun f g => by
    rw [mapIso_pureIso_trans, Iso.refl_trans]
  have h₂ : ∀ {a b d : A} (f : a ≅ b) (g : b ≅ d),
      m.functor.mapIso (V.pureIso (Iso.refl x) (f ≪≫ g)) =
        m.functor.mapIso (V.pureIso (Iso.refl x) f) ≪≫
          m.functor.mapIso (V.pureIso (Iso.refl x) g) := fun f g => by
    rw [mapIso_pureIso_trans, Iso.refl_trans]
  rw [h₁, h₂, V.pureIso_refl, Functor.mapIso_refl, Iso.refl_trans] at h'
  simp only [Iso.trans_assoc] at h'
  replace h' := congrArg Iso.hom h'
  simp only [Iso.trans_hom, cancel_epi] at h'
  simp only [← Category.assoc, cancel_mono] at h'
  ext
  simp only [Iso.trans_hom, ← Category.assoc]
  exact h'

/-- The triangle law gives the triangle equation on objects. -/
theorem triangle_assocObj (h : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r)
    (x w : A) :
    V.assocObj m α x (e.functor.obj V.unitObj) w ≪≫
        m.functor.mapIso (V.pureIso (Iso.refl x) (V.leftUnitObj m e l w)) =
      m.functor.mapIso (V.pureIso (V.rightUnitObj m e r x) (Iso.refl w)) := by
  unfold Pseudomonoid.TriangleLaw at h
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure (V.box.pure x V.unitObj) w)) h
  clear h
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, app_comp,
    app_whiskerLeft, app_whiskerRight, app_associator_hom, app_id,
    categoryStruct_comp_functor, Functor.comp_obj,
    Functor.comp_map, Category.id_comp, Functor.map_id,
    Category.assoc] at h'
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom] at h'
  replace h' := Iso.ext h'
  simp only [appIso_symm, appIso_associator] at h'
  rw [appIso_of_iso α (V.box.mapPure (V.monoidal.tensorHom (𝟙 A) e) (𝟙 A)
      (V.box.pure x V.unitObj) w ≪≫ V.pureIso (V.box.mapPure (𝟙 A) e x V.unitObj) (Iso.refl w)),
    appIso_assocNat_pure, appIso_middleApp_pure,
    appIso_of_iso (V.monoidal.tensorCompLeft A (V.monoidal.tensorHom e (𝟙 A)) m)
      (V.assocPure x V.unitObj w),
    appIso_of_iso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) l) (V.assocPure x V.unitObj w)] at h'
  simp only [appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure, appIso_tensorHomIso_pure,
    V.appIso_assoc_eq, V.appIso_leftUnit_eq, V.appIso_rightUnit_eq, appIso_refl,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj] at h'
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl] at h'
  simp only [categoryStruct_id_functor, Functor.id_obj,
    mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.symm_self_id_assoc, Iso.refl_trans, Iso.trans_refl] at h'
  have h₁ : m.functor.mapIso (V.pureIso (V.rightPure x).symm (V.leftUnitObj m e l w)) =
      m.functor.mapIso (V.pureIso (Iso.refl _) (V.leftUnitObj m e l w)) ≪≫
        m.functor.mapIso (V.pureIso (V.rightPure x).symm (Iso.refl _)) := by
    rw [mapIso_pureIso_trans, Iso.refl_trans, Iso.trans_refl]
  have h₂ : ∀ {a b : A} (f : m.functor.obj ((V.monoidal.tensorHom (𝟙 A) e).functor.obj
      (V.box.pure x V.unitObj)) ≅ a) (g : a ≅ b) {d : A} (j : b ≅ d),
      m.functor.mapIso (V.pureIso (f ≪≫ g ≪≫ j) (Iso.refl w)) =
        m.functor.mapIso (V.pureIso f (Iso.refl w)) ≪≫
          m.functor.mapIso (V.pureIso g (Iso.refl w)) ≪≫
            m.functor.mapIso (V.pureIso j (Iso.refl w)) := by
    intro a b f g d j
    simp only [mapIso_pureIso_trans, Iso.refl_trans]
  rw [h₁, h₂] at h'
  simp only [Iso.trans_assoc] at h'
  replace h' := congrArg Iso.hom h'
  simp only [Iso.trans_hom, cancel_epi] at h'
  simp only [← Category.assoc, cancel_mono] at h'
  ext
  simp only [Iso.trans_hom]
  exact h'

/-- The first hexagon law gives the first hexagon equation on objects. -/
theorem hexagon_assocObj (h : BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators m α c)
    (x y z : A) :
    V.assocObj m α x y z ≪≫ V.braidObj m c x (V.mulObj m y z) ≪≫ V.assocObj m α y z x =
      m.functor.mapIso (V.pureIso (V.braidObj m c x y) (Iso.refl z)) ≪≫
        V.assocObj m α y x z ≪≫
          m.functor.mapIso (V.pureIso (Iso.refl y) (V.braidObj m c x z)) := by
  unfold BalancedPseudomonoid.HexagonLaw at h
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure (V.box.pure x y) z)) h
  clear h
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, app_comp,
    app_whiskerLeft, app_whiskerRight, app_associator_hom, app_id,
    categoryStruct_comp_functor, Functor.comp_obj,
    Functor.comp_map, Category.comp_id, Category.id_comp, Functor.map_id,
    Category.assoc] at h'
  simp only [app_hom_eq, app_inv_eq, ← Functor.mapIso_hom, ← Iso.trans_hom] at h'
  replace h' := Iso.ext h'
  simp only [appIso_symm, appIso_associator] at h'
  let ea := V.assocPure x y z
  let eb := V.box.mapPure (V.symmetric.braiding.bApp A A) (𝟙 A) (V.box.pure x y) z ≪≫
    V.pureIso (V.braidPure x y) (Iso.refl z)
  rw [appIso_of_iso c ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso ea ≪≫
      V.box.mapPure (𝟙 A) m x (V.box.pure y z)),
    appIso_of_iso (V.symmetric.braiding.bNat (𝟙 A) m) ea,
    appIso_of_iso α ((V.symmetric.braiding.bApp A (V.monoidal.tensorObj A A)).functor.mapIso ea ≪≫
      V.braidPure x (V.box.pure y z)),
    appIso_of_iso α eb,
    appIso_of_iso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) c)
      ((V.monoidal.assocApp A A A).functor.mapIso eb ≪≫ V.assocPure y x z),
    appIso_of_iso (V.monoidal.tensorCompLeft A (V.symmetric.braiding.bApp A A) m)
      ((V.monoidal.assocApp A A A).functor.mapIso eb ≪≫ V.assocPure y x z)] at h'
  simp only [appIso_bNat_pure, appIso_hexR_pure, appIso_tensorHomIso_pure,
    appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure,
    V.appIso_assoc_eq, V.appIso_braid_eq, appIso_refl, ea, eb,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj] at h'
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl] at h'
  simp only [categoryStruct_id_functor, Functor.id_obj,
    Functor.comp_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl] at h'
  replace h' := congrArg Iso.hom h'
  simp only [Iso.trans_hom, cancel_epi] at h'
  simp only [← Category.assoc, cancel_mono] at h'
  ext
  simp only [Iso.trans_hom, ← Category.assoc]
  exact h'

/-- The second hexagon law gives the second hexagon equation on objects. -/
theorem hexagon_assocObj' (h : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators m α c)
    (x y z : A) :
    (V.assocObj m α x y z).symm ≪≫ V.braidObj m c (V.mulObj m x y) z ≪≫
        (V.assocObj m α z x y).symm =
      m.functor.mapIso (V.pureIso (Iso.refl x) (V.braidObj m c y z)) ≪≫
        (V.assocObj m α x z y).symm ≪≫
          m.functor.mapIso (V.pureIso (V.braidObj m c x z) (Iso.refl y)) := by
  unfold BalancedPseudomonoid.HexagonLaw' at h
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure x (V.box.pure y z))) h
  clear h
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, app_comp,
    app_whiskerLeft, app_whiskerRight, app_associator_hom, app_id,
    categoryStruct_comp_functor, Functor.comp_obj,
    Functor.comp_map, Category.comp_id, Category.id_comp, Functor.map_id,
    Category.assoc] at h'
  simp only [app_hom_eq, app_inv_eq, ← Functor.mapIso_hom, ← Iso.trans_hom] at h'
  replace h' := Iso.ext h'
  simp only [appIso_symm, appIso_associator] at h'
  let ea := V.box.assocInvPure (V.assocPure x y z)
  let eb := V.box.mapPure (𝟙 A) (V.symmetric.braiding.bApp A A) x (V.box.pure y z) ≪≫
    V.pureIso (Iso.refl x) (V.braidPure y z)
  rw [appIso_of_iso c ((V.monoidal.tensorHom m (𝟙 A)).functor.mapIso ea ≪≫
      V.box.mapPure m (𝟙 A) (V.box.pure x y) z),
    appIso_of_iso (V.symmetric.braiding.bNat m (𝟙 A)) ea,
    appIso_of_iso (Pseudomonoid.assocInv m α)
      ((V.symmetric.braiding.bApp (V.monoidal.tensorObj A A) A).functor.mapIso ea ≪≫
        V.braidPure (V.box.pure x y) z),
    appIso_of_iso (Pseudomonoid.assocInv m α) eb,
    appIso_of_iso (V.monoidal.tensorHomIso c (Iso.refl (𝟙 A)))
      ((V.monoidal.assocInvApp A A A).functor.mapIso eb ≪≫
        V.box.assocInvPure (V.assocPure x z y)),
    appIso_of_iso (V.monoidal.tensorCompRight (V.symmetric.braiding.bApp A A) m A)
      ((V.monoidal.assocInvApp A A A).functor.mapIso eb ≪≫
        V.box.assocInvPure (V.assocPure x z y))] at h'
  simp only [appIso_bNat_pure, appIso_hexS_pure, appIso_tensorHomIso_pure,
    appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure,
    V.appIso_assocInv_eq, V.appIso_braid_eq, appIso_refl, ea, eb,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj] at h'
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl] at h'
  simp only [categoryStruct_id_functor, Functor.id_obj,
    Functor.comp_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl] at h'
  replace h' := congrArg Iso.hom h'
  simp only [Iso.trans_hom, cancel_epi] at h'
  simp only [← Category.assoc, cancel_mono] at h'
  ext
  simp only [Iso.trans_hom, ← Category.assoc]
  exact h'

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
