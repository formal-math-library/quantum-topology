/-
Lifts, restrictions and descent of maps in a stack in groupoids.
-/
import Canon.ClassicalLanglands.AlgebraicStack

/-!
# Lifts and descent of maps in a stack in groupoids

In a category fibred in groupoids a map into an object is the same as a map of bases together
with its lift, every object restricts along every map into its base, and in a stack a compatible
family of maps on the members of a covering sieve comes from exactly one map.
-/

noncomputable section

universe w v w' v'

open CategoryTheory

namespace CategoryTheory.Functor

namespace IsFiberedInGroupoids

variable {𝒮 : Type w'} [Category.{v'} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ 𝒮}
  [p.IsFiberedInGroupoids]

/-- A map lifts uniquely through any map with a given map of bases. -/
theorem existsUnique_lift {a b c : 𝒳} (h : b ⟶ c) (k : a ⟶ c) (g : p.obj a ⟶ p.obj b)
    (hg : g ≫ p.map h = p.map k) : ∃! χ : a ⟶ b, p.map χ = g ∧ χ ≫ h = k := by
  have : p.IsHomLift (g ≫ p.map h) k := hg ▸ (inferInstance : p.IsHomLift (p.map k) k)
  obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ :=
    IsStronglyCartesian.universal_property' (p := p) (f := p.map h) (φ := h) g k
  refine ⟨χ, ⟨(IsHomLift.eq_of_isHomLift p g χ).symm, h₂⟩, fun χ' ⟨e₁, e₂⟩ => hu χ' ⟨?_, e₂⟩⟩
  subst e₁
  infer_instance

/-- Two maps with the same map of bases and the same composite with a map are equal. -/
theorem hom_ext {a b c : 𝒳} (h : b ⟶ c) {f g : a ⟶ b} (hp : p.map f = p.map g)
    (hh : f ≫ h = g ≫ h) : f = g :=
  (existsUnique_lift h (g ≫ h) (p.map g) (p.map_comp g h).symm).unique ⟨hp, hh⟩ ⟨rfl, rfl⟩

/-- A map over an isomorphism is an isomorphism. -/
theorem isIso_of_isIso_map {a b : 𝒳} (φ : a ⟶ b) [IsIso (p.map φ)] : IsIso φ := by
  obtain ⟨ψ, ⟨h₁, h₂⟩, -⟩ := existsUnique_lift φ (𝟙 b) (CategoryTheory.inv (p.map φ)) (by simp)
  exact ⟨ψ, hom_ext (p := p) φ (by simp [h₁]) (by simp [h₂]), h₂⟩

variable (p) in
theorem exists_restrict (a : 𝒳) {R : 𝒮} (f : R ⟶ p.obj a) :
    ∃ (b : 𝒳) (φ : b ⟶ a) (h : p.obj b = R), p.map φ = eqToHom h ≫ f := by
  obtain ⟨b, φ, hφ⟩ := IsFiberedInGroupoids.exists_lift (p := p) f
  exact ⟨b, φ, IsHomLift.domain_eq p f φ, by simpa using IsHomLift.fac' p f φ⟩

/-- The restriction of an object along a map into its base. -/
def restrict (p : 𝒳 ⥤ 𝒮) [p.IsFiberedInGroupoids] (a : 𝒳) {R : 𝒮} (f : R ⟶ p.obj a) : 𝒳 :=
  (exists_restrict p a f).choose

/-- The map of the restriction to the object. -/
def restrictMap (p : 𝒳 ⥤ 𝒮) [p.IsFiberedInGroupoids] (a : 𝒳) {R : 𝒮} (f : R ⟶ p.obj a) :
    restrict p a f ⟶ a :=
  (exists_restrict p a f).choose_spec.choose

variable (p) in
theorem restrict_obj (a : 𝒳) {R : 𝒮} (f : R ⟶ p.obj a) : p.obj (restrict p a f) = R :=
  (exists_restrict p a f).choose_spec.choose_spec.choose

variable (p) in
@[simp]
theorem map_restrictMap (a : 𝒳) {R : 𝒮} (f : R ⟶ p.obj a) :
    p.map (restrictMap p a f) = eqToHom (restrict_obj p a f) ≫ f :=
  (exists_restrict p a f).choose_spec.choose_spec.choose_spec

section

variable {a c : 𝒳} {R : 𝒮} {f : R ⟶ p.obj a} (k : c ⟶ a) (g : p.obj c ⟶ R) (hg : g ≫ f = p.map k)

/-- The map to a restriction given by a map to the object and a map of bases. -/
def toRestrict : c ⟶ restrict p a f :=
  (existsUnique_lift (restrictMap p a f) k (g ≫ eqToHom (restrict_obj p a f).symm)
    (by simp [hg])).choose

@[simp]
theorem map_toRestrict :
    p.map (toRestrict k g hg) = g ≫ eqToHom (restrict_obj p a f).symm :=
  (existsUnique_lift (restrictMap p a f) k _ (by simp [hg])).choose_spec.1.1

@[reassoc (attr := simp)]
theorem toRestrict_comp : toRestrict k g hg ≫ restrictMap p a f = k :=
  (existsUnique_lift (restrictMap p a f) k (g ≫ eqToHom (restrict_obj p a f).symm)
    (by simp [hg])).choose_spec.1.2

end

/-- Two maps to a restriction are equal if their composites to the object and their maps of bases
are. -/
theorem restrict_hom_ext {a c : 𝒳} {R : 𝒮} {f : R ⟶ p.obj a} {χ χ' : c ⟶ restrict p a f}
    (hp : p.map χ = p.map χ') (h : χ ≫ restrictMap p a f = χ' ≫ restrictMap p a f) : χ = χ' :=
  hom_ext _ hp h

variable (p) in
/-- The restrictions of an object along all maps into a scheme over its base. -/
@[reducible]
def restrictionsFunctor (b : 𝒳) {S : 𝒮} (g : S ⟶ p.obj b) : Over S ⥤ 𝒳 where
  obj Y := restrict p b (Y.hom ≫ g)
  map {Y Z} h := toRestrict (f := Z.hom ≫ g) (restrictMap p b (Y.hom ≫ g))
    (eqToHom (restrict_obj p b _) ≫ h.left) (by simp)
  map_id Y := restrict_hom_ext (by simp) (by simp)
  map_comp h h' := restrict_hom_ext (by simp) (by simp)

theorem restrictionsFunctor_comp (b : 𝒳) {S : 𝒮} (g : S ⟶ p.obj b) :
    restrictionsFunctor p b g ⋙ p = Over.forget S :=
  Functor.ext (fun Y => restrict_obj p b _) fun Y Z h => by simp [restrictionsFunctor]

variable (p) in
/-- The restrictions of an object along all maps into a scheme over its base, as a map from this
scheme to the fibred category. -/
def restrictions (b : 𝒳) {S : 𝒮} (g : S ⟶ p.obj b) :
    BasedFunctor (BasedCategory.ofFunctor (Over.forget S)) (BasedCategory.ofFunctor p) where
  toFunctor := restrictionsFunctor p b g
  w := restrictionsFunctor_comp b g

/-- The map of the restrictions of two objects given by a map between them. -/
def restrictionsMap {a b : 𝒳} {g : p.obj a ⟶ p.obj b} (φ : a ⟶ b) (hφ : p.map φ = g) :
    restrictionsFunctor p a (𝟙 (p.obj a)) ⟶ restrictionsFunctor p b g where
  app Y := toRestrict (f := Y.hom ≫ g) (restrictMap p a (Y.hom ≫ 𝟙 _) ≫ φ)
    (eqToHom (restrict_obj p a _)) (by simp [hφ])
  naturality Y Z h := by
    dsimp only [restrictionsFunctor]
    exact restrict_hom_ext (by simp) (by simp)

theorem map_restrictionsMap_app {a b : 𝒳} {g : p.obj a ⟶ p.obj b} (φ : a ⟶ b)
    (hφ : p.map φ = g) (Y : Over (p.obj a)) : p.map ((restrictionsMap φ hφ).app Y) =
      eqToHom (restrict_obj p a _) ≫ 𝟙 Y.left ≫ eqToHom (restrict_obj p b _).symm :=
  (map_toRestrict _ _ (by simp [hφ])).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)

theorem restrictionsMap_app_comp {a b : 𝒳} {g : p.obj a ⟶ p.obj b} (φ : a ⟶ b)
    (hφ : p.map φ = g) (Y : Over (p.obj a)) :
    (restrictionsMap φ hφ).app Y ≫ restrictMap p b (Y.hom ≫ g) =
      restrictMap p a (Y.hom ≫ 𝟙 (p.obj a)) ≫ φ :=
  toRestrict_comp _ _ (by simp [hφ])

/-- A map of the restrictions over the identity of the bases, as a map of maps from their common
base. -/
def basedHom {a b : 𝒳} {S : 𝒮} {f : S ⟶ p.obj a} {g : S ⟶ p.obj b}
    (α : restrictionsFunctor p a f ⟶ restrictionsFunctor p b g)
    (h : ∀ Y : Over S, p.map (α.app Y) =
      eqToHom (restrict_obj p a _) ≫ 𝟙 Y.left ≫ eqToHom (restrict_obj p b _).symm) :
    restrictions p a f ⟶ restrictions p b g where
  toNatTrans := α
  isHomLift' := fun (Y : Over S) =>
    IsHomLift.of_fac' p _ _ (restrict_obj p a _) (restrict_obj p b _) (h Y)

end IsFiberedInGroupoids

namespace IsStackInGroupoids

open IsFiberedInGroupoids

variable {𝒮 : Type w'} [Category.{v'} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ 𝒮}

/-- **Descent of maps**: over a given map of bases, a family of maps on the members of a covering
sieve that is compatible with restriction comes from exactly one map. -/
theorem existsUnique_hom_over {J : GrothendieckTopology 𝒮} [p.IsStackInGroupoids J] {a b : 𝒳}
    (g : p.obj a ⟶ p.obj b) (R : Sieve (p.obj a)) (hR : R ∈ J (p.obj a))
    (u : ∀ ⦃c : 𝒳⦄ (m : c ⟶ a), R (p.map m) → (c ⟶ b))
    (hu : ∀ ⦃c : 𝒳⦄ (m : c ⟶ a) (hm : R (p.map m)), p.map (u m hm) = p.map m ≫ g)
    (hcomp : ∀ ⦃c' c : 𝒳⦄ (n : c' ⟶ c) (m : c ⟶ a) (hm : R (p.map m)) (hnm : R (p.map (n ≫ m))),
      u (n ≫ m) hnm = n ≫ u m hm) :
    ∃! φ : a ⟶ b, p.map φ = g ∧ ∀ ⦃c : 𝒳⦄ (m : c ⟶ a) (hm : R (p.map m)), m ≫ φ = u m hm := by
  have := IsStackInGroupoids.toIsFiberedInGroupoids (p := p) (J := J)
  have := IsStackInGroupoids.isEquivalence_restriction (p := p) R hR
  have hmem (Y : R.arrows.category) :
      R (p.map (restrictMap p a (Y.obj.hom ≫ 𝟙 (p.obj a)))) := by
    simp only [map_restrictMap, Category.comp_id]
    exact R.downward_closed Y.property _
  have hu' ⦃c : 𝒳⦄ {m m' : c ⟶ a} (e : m = m') (hm : R (p.map m)) :
      u m hm = u m' (e ▸ hm) := by
    subst e; rfl
  have hbase (Y : R.arrows.category) : eqToHom (restrict_obj p a (Y.obj.hom ≫ 𝟙 (p.obj a))) ≫
      Y.obj.hom ≫ g = p.map (u _ (hmem Y)) := by
    simp [hu _ (hmem Y)]
  let α₁ : ObjectProperty.ι (fun f : Over (p.obj a) => R f.hom) ⋙ restrictionsFunctor p a (𝟙 (p.obj a)) ⟶
      ObjectProperty.ι _ ⋙ restrictionsFunctor p b g :=
    { app := fun Y => toRestrict (f := Y.obj.hom ≫ g) (u _ (hmem Y))
        (eqToHom (restrict_obj p a _)) (hbase Y)
      naturality := fun Y Z h => by
        dsimp only [Functor.comp_map, Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.ι_map,
          restrictionsFunctor]
        refine restrict_hom_ext (by simp) ?_
        simp only [Category.assoc, toRestrict_comp]
        rw [← hcomp _ _ (hmem Z)
          (by rw [toRestrict_comp]; exact hmem Y)]
        exact hu' (toRestrict_comp _ _ _) _ }
  let α : (p.restrictionFunctor R).obj (restrictions p a (𝟙 (p.obj a))) ⟶
      (p.restrictionFunctor R).obj (restrictions p b g) :=
    { toNatTrans := α₁
      isHomLift' := fun (Y : R.arrows.category) =>
        IsHomLift.of_fac' p _ _ (restrict_obj p a _) (restrict_obj p b _)
          (Eq.trans (map_toRestrict _ _ (hbase Y)) (congrArg (_ ≫ ·) (Category.id_comp _).symm)) }
  let β : restrictions p a (𝟙 (p.obj a)) ⟶ restrictions p b g :=
    (p.restrictionFunctor R).preimage α
  let e : restrictionsFunctor p a (𝟙 (p.obj a)) ⟶ restrictionsFunctor p b g := β.toNatTrans
  have he (Y : R.arrows.category) : e.app Y.obj = α₁.app Y :=
    congrArg (fun t => t.toNatTrans.app Y) ((p.restrictionFunctor R).map_preimage α)
  let ma := restrictMap p a ((Over.mk (𝟙 (p.obj a))).hom ≫ 𝟙 (p.obj a))
  have : IsIso (p.map ma) := by
    rw [map_restrictMap]
    exact inferInstanceAs (IsIso (eqToHom _ ≫ 𝟙 _ ≫ 𝟙 _))
  have := isIso_of_isIso_map (p := p) ma
  let φ : a ⟶ b := CategoryTheory.inv ma ≫ e.app (Over.mk (𝟙 (p.obj a))) ≫
    restrictMap p b ((Over.mk (𝟙 (p.obj a))).hom ≫ g)
  have happ (Y : Over (p.obj a)) :
      p.map (e.app Y) = eqToHom (restrict_obj p a _) ≫ eqToHom (restrict_obj p b _).symm :=
    haveI : p.IsHomLift (𝟙 Y.left) (e.app Y) := β.isHomLift' Y
    (IsHomLift.fac' p (𝟙 Y.left) (e.app Y)).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  have hφ : p.map φ = g := by
    simp only [φ, Functor.map_comp, Functor.map_inv, IsIso.inv_comp_eq]
    simp [ma, happ]
  have hnat (Y : Over (p.obj a)) : e.app Y ≫ restrictMap p b (Y.hom ≫ g) =
      restrictMap p a (Y.hom ≫ 𝟙 (p.obj a)) ≫ φ := by
    let t : Y ⟶ Over.mk (𝟙 (p.obj a)) := Over.homMk Y.hom (Category.comp_id _)
    have ht : (restrictionsFunctor p a (𝟙 (p.obj a))).map t ≫ ma =
        restrictMap p a (Y.hom ≫ 𝟙 (p.obj a)) := toRestrict_comp _ _ (by simp [t])
    have htb : (restrictionsFunctor p b g).map t ≫ restrictMap p b _ =
        restrictMap p b (Y.hom ≫ g) := toRestrict_comp _ _ (by simp [t])
    rw [← ht, ← htb, ← e.naturality_assoc]
    simp [φ]
  refine ⟨φ, ⟨hφ, fun c m hm => ?_⟩, fun φ' ⟨hφ', hφ''⟩ => ?_⟩
  · let Y : R.arrows.category := ⟨Over.mk (p.map m), hm⟩
    let n : c ⟶ restrict p a (Y.obj.hom ≫ 𝟙 (p.obj a)) :=
      toRestrict m (𝟙 (p.obj c)) (by simp [Y])
    have hn : n ≫ restrictMap p a (Y.obj.hom ≫ 𝟙 (p.obj a)) = m := toRestrict_comp _ _ _
    have hβ : e.app Y.obj ≫ restrictMap p b (Y.obj.hom ≫ g) = u _ (hmem Y) :=
      (congrArg (· ≫ restrictMap p b (Y.obj.hom ≫ g)) (he Y)).trans (toRestrict_comp _ _ (hbase Y))
    rw [hnat] at hβ
    rw [← hu' hn (by rw [hn]; exact hm), hcomp n _ (hmem Y), ← hβ, reassoc_of% hn]
  · have hpt (Y : R.arrows.category) : (restrictionsMap φ' hφ').app Y.obj = α₁.app Y :=
      restrict_hom_ext (p := p)
        ((map_restrictionsMap_app φ' hφ' Y.obj).trans
          ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (map_toRestrict _ _ (hbase Y)).symm))
        ((restrictionsMap_app_comp φ' hφ' Y.obj).trans
          ((hφ'' _ (hmem Y)).trans (toRestrict_comp _ _ (hbase Y)).symm))
    let γ := basedHom (restrictionsMap φ' hφ') (map_restrictionsMap_app φ' hφ')
    have hγ : γ = β := (p.restrictionFunctor R).map_injective
      ((BasedNatTrans.ext _ _ (NatTrans.ext (funext hpt))).trans
        ((p.restrictionFunctor R).map_preimage α).symm)
    have key : restrictionsMap φ' hφ' = e :=
      congrArg (fun t : restrictions p a (𝟙 (p.obj a)) ⟶ restrictions p b g =>
        (t.toNatTrans : restrictionsFunctor p a (𝟙 (p.obj a)) ⟶ restrictionsFunctor p b g)) hγ
    have h : e.app (Over.mk (𝟙 (p.obj a))) ≫ restrictMap p b _ = ma ≫ φ' := by
      rw [← key]; exact restrictionsMap_app_comp φ' hφ' _
    rw [← cancel_epi ma, ← h]
    simp [φ]

/-- **Descent of maps**: a family of maps on the members of a covering sieve that is compatible
with restriction comes from exactly one map, if their maps of bases do. -/
theorem existsUnique_hom {J : GrothendieckTopology 𝒮} [p.IsStackInGroupoids J] {a b : 𝒳}
    (R : Sieve (p.obj a)) (hR : R ∈ J (p.obj a))
    (hb : Presieve.IsSheafFor (yoneda.obj (p.obj b)) R.arrows)
    (u : ∀ ⦃c : 𝒳⦄ (m : c ⟶ a), R (p.map m) → (c ⟶ b))
    (hcomp : ∀ ⦃c' c : 𝒳⦄ (n : c' ⟶ c) (m : c ⟶ a) (hm : R (p.map m)) (hnm : R (p.map (n ≫ m))),
      u (n ≫ m) hnm = n ≫ u m hm) :
    ∃! φ : a ⟶ b, ∀ ⦃c : 𝒳⦄ (m : c ⟶ a) (hm : R (p.map m)), m ≫ φ = u m hm := by
  have := IsStackInGroupoids.toIsFiberedInGroupoids (p := p) (J := J)
  have hmem {Z : 𝒮} {h : Z ⟶ p.obj a} (hh : R h) : R (p.map (restrictMap p a h)) := by
    rw [map_restrictMap]
    exact R.downward_closed hh _
  have hu' ⦃c : 𝒳⦄ {m m' : c ⟶ a} (e : m = m') (hm : R (p.map m)) :
      u m hm = u m' (e ▸ hm) := by
    subst e; rfl
  let x : Presieve.FamilyOfElements (yoneda.obj (p.obj b)) R.arrows := fun Z h hh =>
    eqToHom (restrict_obj p a h).symm ≫ p.map (u _ (hmem hh))
  have hx {c : 𝒳} (m : c ⟶ a) (hm : R (p.map m)) : p.map (u m hm) = x (p.map m) hm := by
    have hn : toRestrict m (𝟙 (p.obj c)) (Category.id_comp _) ≫ restrictMap p a (p.map m) = m :=
      toRestrict_comp _ _ _
    have hnm : R (p.map (toRestrict m (𝟙 (p.obj c)) (Category.id_comp _) ≫
        restrictMap p a (p.map m))) := by rw [hn]; exact hm
    have h := congrArg p.map (hcomp _ _ (hmem hm) hnm)
    rw [Functor.map_comp, map_toRestrict, Category.id_comp] at h
    exact (congrArg p.map (hu' hn _).symm).trans h
  have hxc : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z h k hh
    have hn : toRestrict (restrictMap p a (k ≫ h)) (eqToHom (restrict_obj p a _) ≫ k) (by simp) ≫
        restrictMap p a h = restrictMap p a (k ≫ h) := toRestrict_comp _ _ _
    have hnm : R (p.map (toRestrict (restrictMap p a (k ≫ h))
        (eqToHom (restrict_obj p a (k ≫ h)) ≫ k) (by simp) ≫ restrictMap p a h)) := by
      rw [hn]; exact hmem (R.downward_closed hh k)
    have h' := congrArg p.map (hcomp _ _ (hmem hh) hnm)
    rw [Functor.map_comp, map_toRestrict] at h'
    change eqToHom _ ≫ p.map _ = k ≫ eqToHom _ ≫ p.map _
    rw [← cancel_epi (eqToHom (restrict_obj p a (k ≫ h))), eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, ← Category.assoc, ← Category.assoc]
    exact (congrArg p.map (hu' hn _).symm).trans h'
  obtain ⟨g, hg, hgu⟩ := hb x hxc
  obtain ⟨φ, ⟨-, hφ⟩, hφu⟩ := existsUnique_hom_over g R hR u
    (fun c m hm => (hx m hm).trans (hg _ hm).symm) hcomp
  refine ⟨φ, hφ, fun φ' hφ' => hφu φ' ⟨hgu _ fun Z h hh => ?_, hφ'⟩⟩
  change h ≫ p.map φ' = eqToHom _ ≫ p.map (u _ _)
  rw [← hφ' _ (hmem hh)]
  simp

end IsStackInGroupoids

end CategoryTheory.Functor
