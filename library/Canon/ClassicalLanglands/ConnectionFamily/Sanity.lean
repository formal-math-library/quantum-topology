/-
Tests for families of torsors with connection.
-/
import Canon.ClassicalLanglands.ConnectionFamily
import Canon.ClassicalLanglands.TorsorConnection.Sanity
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ParameterConnection
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.TransportConnection
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.MultiplicativePoints

/-!
# Tests for families of torsors with connection

* connections along `X` on the trivial torsor on `X × S` are the maps from (first neighbourhood of
  the diagonal of `X`) `× S` to the group that are `1` on the diagonal;
* for `S` a point these are the connections on the trivial torsor on `X`;
* for `X` a point there is exactly one, whatever `S` is: there is nothing along `S`;
* a map `c` to the group over a map of algebras carries one point to another by the gauge rule,
  so points pull back along maps of algebras, over which the projection to algebras takes them;
  every point has such inverse images, with their universal property, and maps over an isomorphism
  of algebras are isomorphisms;
* for the multiplicative group on itself two local systems on the trivial bundle differ; they are
  isomorphic by a gauge transformation and not by the identity of the bundle;
* over a field the rank-one local systems `t ^ a` and `t ^ b` on the multiplicative group are
  isomorphic exactly if `a - b` is an integer;
* over a ring that contains the rational numbers local systems are bundles on the product of
  `Spec R` with the de Rham space of `X`, that is, bundles on `X × Spec R` with a descent datum for
  all pairs of points that agree modulo nilpotents; the maps agree too.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped MonObj
open AlgebraicGeometry.SchemeTorsor (MapOver IsIdOnSection ConnectionAlongFst pointAlong)
open AlgebraicGeometry.SchemeTorsor.ConnectionSanity
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)

namespace ClassicalLanglands.ConnectionFamilySanity

set_option backward.isDefEq.respectTransparency false

section Trivial

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {Y Y' N N' : Over B}

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- An isomorphism of torsors is one of the total spaces. -/
theorem isIso_hom {P Q : SchemeTorsor G Y} (e : P ≅ Q) : IsIso e.hom.hom :=
  ⟨e.inv.hom, by rw [← SchemeTorsor.comp_hom, e.hom_inv_id, SchemeTorsor.id_hom],
    by rw [← SchemeTorsor.comp_hom, e.inv_hom_id, SchemeTorsor.id_hom]⟩

/-- The isomorphism of two inverse images of the trivial torsor given by a map to the group. -/
def inclIso (p₂ p₁ : N ⟶ Y) (g : N ⟶ G) :
    (SchemeTorsor.trivial G Y).pullback p₂ ≅ (SchemeTorsor.trivial G Y).pullback p₁ :=
  (incl p₂).symm ≪≫ translate g ≪≫ incl p₁

theorem incl_inclIso (p₂ p₁ : N ⟶ Y) (g : N ⟶ G) :
    (incl p₂).hom.hom ≫ (inclIso p₂ p₁ g).hom.hom = translateMap g ≫ (incl p₁).hom.hom := by
  simp only [inclIso, Iso.trans_hom, Iso.symm_hom, SchemeTorsor.comp_hom]
  rw [← Category.assoc, ← SchemeTorsor.comp_hom, Iso.hom_inv_id, SchemeTorsor.id_hom,
    Category.id_comp]
  rfl

/-- The map to the group of an isomorphism of two inverse images of the trivial torsor. -/
def valueBetween (p₂ p₁ : N ⟶ Y)
    (e : (SchemeTorsor.trivial G Y).pullback p₂ ≅ (SchemeTorsor.trivial G Y).pullback p₁) :
    N ⟶ G :=
  value ((incl p₂).hom ≫ e.hom ≫ (incl p₁).inv)

theorem valueBetween_inclIso (p₂ p₁ : N ⟶ Y) (g : N ⟶ G) :
    valueBetween p₂ p₁ (inclIso p₂ p₁ g) = g := by
  simp [valueBetween, inclIso, value_translate]

theorem eq_inclIso (p₂ p₁ : N ⟶ Y)
    (e : (SchemeTorsor.trivial G Y).pullback p₂ ≅ (SchemeTorsor.trivial G Y).pullback p₁) :
    e = inclIso p₂ p₁ (valueBetween p₂ p₁ e) := by
  ext1
  simp only [inclIso, Iso.trans_hom, Iso.symm_hom, valueBetween, ← eq_translate]
  simp

/-- Such an isomorphism is the identity on a common section exactly when the map is `1` there. -/
theorem isIdOnSection_iff (d : Y ⟶ N) (p₂ p₁ : N ⟶ Y) (h₂ : d ≫ p₂ = 𝟙 Y) (h₁ : d ≫ p₁ = 𝟙 Y)
    (g : N ⟶ G) :
    IsIdOnSection (SchemeTorsor.trivial G Y) d p₂ p₁ h₂ h₁ (inclIso p₂ p₁ g) ↔ d ≫ g = 1 := by
  have := isIso_hom (incl (G := G) p₁)
  rw [IsIdOnSection, ← lift_incl, ← lift_incl, Category.assoc, incl_inclIso, ← Category.assoc,
    cancel_mono]
  constructor
  · intro h
    have h' := congrArg (fun t => lift (𝟙 Y) (1 : Y ⟶ G) ≫ t ≫ snd N G) h
    simpa [translateMap, MonObj.comp_mul, MonObj.comp_one] using h'
  · intro h
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [translateMap, MonObj.comp_mul, MonObj.comp_one, h]

/-- A map of trivial torsors over `f`: `(y, h) ↦ (f y, c y * h)`. -/
def mapBase (f : Y' ⟶ Y) (c : Y' ⟶ G) :
    MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y) :=
  MapOver.compOver (MapOver.ofIso (translate c))
    ({ hom := lift (fst Y' G ≫ f) (snd Y' G)
       isPullback := isPullback_map_fst f G
       act_hom := by
        rw [trivial_act, trivial_act]
        apply CartesianMonoidalCategory.hom_ext <;> simp [SchemeTorsor.trivial, MonObj.comp_mul] } :
      MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y))
    (Category.id_comp f)

theorem mapBase_hom (f : Y' ⟶ Y) (c : Y' ⟶ G) :
    (mapBase f c).hom = lift (fst Y' G ≫ f) ((fst Y' G ≫ c) * snd Y' G) := by
  change translateMap c ≫ lift (fst Y' G ≫ f) (snd Y' G) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [translateMap]

theorem incl_pulledBack (f : Y' ⟶ Y) (c : Y' ⟶ G) (p' : N' ⟶ Y') (p : N ⟶ Y) (g : N' ⟶ N)
    (w : g ≫ p = p' ≫ f) :
    (incl p').hom.hom ≫ ((mapBase f c).pulledBack p' p g w).hom =
      (mapBase g (p' ≫ c)).hom ≫ (incl p).hom.hom := by
  apply ((SchemeTorsor.trivial G Y).isPullback_pullbackFst p).hom_ext
  · rw [Category.assoc, MapOver.pulledBack_fst, Category.assoc, incl_fst, incl_fst_assoc,
      mapBase_hom, mapBase_hom]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [SchemeTorsor.trivial, MonObj.comp_mul, w]
  · rw [Category.assoc, MapOver.pulledBack_proj, incl_proj_assoc, Category.assoc, incl_proj,
      mapBase_hom]
    simp [SchemeTorsor.trivial]

/-- The gauge rule: `c` over `f` commutes with the isomorphisms of `a'` and `a` exactly when
`p₁'^* c * a' = g^* a * p₂'^* c`. -/
theorem commutes_iff (f : Y' ⟶ Y) (c : Y' ⟶ G) (p₂' p₁' : N' ⟶ Y') (p₂ p₁ : N ⟶ Y)
    (g : N' ⟶ N) (w₂ : g ≫ p₂ = p₂' ≫ f) (w₁ : g ≫ p₁ = p₁' ≫ f) (a' : N' ⟶ G) (a : N ⟶ G) :
    (mapBase f c).Commutes g w₂ w₁ (inclIso p₂' p₁' a') (inclIso p₂ p₁ a) ↔
      (p₁' ≫ c) * a' = (g ≫ a) * (p₂' ≫ c) := by
  have := isIso_hom (incl (G := G) p₂')
  have := isIso_hom (incl (G := G) p₁)
  rw [MapOver.Commutes, ← cancel_epi (incl (G := G) p₂').hom.hom, ← Category.assoc,
    incl_inclIso, Category.assoc, incl_pulledBack, ← Category.assoc (incl p₂').hom.hom,
    incl_pulledBack, Category.assoc, incl_inclIso, ← Category.assoc, ← Category.assoc,
    cancel_mono]
  constructor
  · intro h
    have h' := congrArg (fun t => lift (𝟙 N') (1 : N' ⟶ G) ≫ t ≫ snd N G) h
    simpa [mapBase_hom, translateMap, MonObj.comp_mul, MonObj.comp_one] using h'
  · intro h
    rw [mapBase_hom, mapBase_hom]
    apply CartesianMonoidalCategory.hom_ext
    · simp [translateMap]
    · simp only [translateMap, MonObj.comp_mul, Category.assoc, lift_snd, lift_fst_assoc,
        ← mul_assoc]
      rw [← MonObj.comp_mul, ← MonObj.comp_mul, h]

/-- Every map of trivial torsors over `f` is given by a map to the group. -/
theorem exists_eq_mapBase {f : Y' ⟶ Y}
    (m : MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y)) :
    ∃ c, m = mapBase f c := by
  let m₀ : Y' ⊗ G ⟶ Y ⊗ G := m.hom
  have h : lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫ m₀ =
      lift (fst (Y' ⊗ G) G ≫ m₀) (snd (Y' ⊗ G) G) ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) := m.act_hom
  have h' := congrArg (fun t => lift (lift (fst Y' G) 1) (snd Y' G) ≫ t ≫ snd Y G) h
  have e : lift (fst Y' G) 1 = fst Y' G ≫ lift (𝟙 Y') (1 : Y' ⟶ G) := by simp [MonObj.comp_one]
  refine ⟨lift (𝟙 Y') 1 ≫ m₀ ≫ snd Y G, SchemeTorsor.MapOver.ext ?_⟩
  rw [mapBase_hom]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    exact m.isPullback.w
  · rw [lift_snd]
    simp only [comp_lift_assoc, lift_fst, lift_snd, MonObj.comp_mul, Category.assoc, lift_fst_assoc,
      one_mul, lift_fst_snd, Category.id_comp] at h'
    exact h'.trans (by rw [e, Category.assoc])

end Trivial

section Family

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {X S : Over B} [IsSeparated X.hom]

/-- The connection along `X` of a map to the group that is `1` on the diagonal. -/
def ofFamilyMap (g : firstOver X ⊗ S ⟶ G) (hg : firstDiag X ▷ S ≫ g = 1) :
    ConnectionAlongFst (SchemeTorsor.trivial G (X ⊗ S)) where
  iso := inclIso (firstSnd X ▷ S) (firstFst X ▷ S) g
  iso_diag := (isIdOnSection_iff _ _ _ _ _ g).2 hg

/-- The map to the group of a connection along `X` on the trivial torsor. -/
def familyMap (γ : ConnectionAlongFst (SchemeTorsor.trivial G (X ⊗ S))) : firstOver X ⊗ S ⟶ G :=
  valueBetween (firstSnd X ▷ S) (firstFst X ▷ S) γ.iso

theorem familyMap_ofFamilyMap (g : firstOver X ⊗ S ⟶ G) (hg : firstDiag X ▷ S ≫ g = 1) :
    familyMap (ofFamilyMap g hg) = g :=
  valueBetween_inclIso (firstSnd X ▷ S) (firstFst X ▷ S) g

theorem iso_eq_inclIso (γ : ConnectionAlongFst (SchemeTorsor.trivial G (X ⊗ S))) :
    γ.iso = inclIso (firstSnd X ▷ S) (firstFst X ▷ S) (familyMap γ) :=
  eq_inclIso (firstSnd X ▷ S) (firstFst X ▷ S) γ.iso

/-- The map of a connection along `X` is `1` on the diagonal. -/
theorem diag_familyMap (γ : ConnectionAlongFst (SchemeTorsor.trivial G (X ⊗ S))) :
    firstDiag X ▷ S ≫ familyMap γ = 1 :=
  (isIdOnSection_iff _ _ _ _ _ _).1 (iso_eq_inclIso γ ▸ γ.iso_diag)

/-- Connections along `X` on the trivial torsor on `X × S` are the maps to the group that are `1`
on the diagonal. -/
theorem bijective_familyMap :
    Function.Bijective fun γ : ConnectionAlongFst (SchemeTorsor.trivial G (X ⊗ S)) =>
      (⟨familyMap γ, diag_familyMap γ⟩ :
        {g : firstOver X ⊗ S ⟶ G // firstDiag X ▷ S ≫ g = 1}) := by
  refine ⟨fun γ δ h => ConnectionAlongFst.ext ?_, fun g => ⟨ofFamilyMap g.1 g.2, Subtype.ext ?_⟩⟩
  · rw [iso_eq_inclIso γ, iso_eq_inclIso δ, show familyMap γ = familyMap δ from
      congrArg Subtype.val h]
  · exact familyMap_ofFamilyMap g.1 g.2

/-- The trivial bundle has a connection along `X`. -/
theorem nonempty_connectionAlongFst :
    Nonempty (ConnectionAlongFst (SchemeTorsor.trivial G (X ⊗ S))) :=
  ⟨ofFamilyMap 1 (MonObj.comp_one _)⟩

/-- Maps that are `1` on a section and maps from an isomorphic scheme that are `1` on the
transported section are the same. -/
def mapsEquiv {Y Y' N N' : Over B} (r : N' ≅ N) (q : Y' ≅ Y) (d : Y ⟶ N) (d' : Y' ⟶ N')
    (hd : d' ≫ r.hom = q.hom ≫ d) :
    {g : N' ⟶ G // d' ≫ g = 1} ≃ {g : N ⟶ G // d ≫ g = 1} where
  toFun g := ⟨r.inv ≫ g.1, by
    have h : d ≫ r.inv = q.inv ≫ d' := by
      rw [← cancel_mono r.hom, Category.assoc, Category.assoc, r.inv_hom_id, Category.comp_id, hd,
        q.inv_hom_id_assoc]
    rw [← Category.assoc, h, Category.assoc, g.2, MonObj.comp_one]⟩
  invFun g := ⟨r.hom ≫ g.1, by rw [← Category.assoc, hd, Category.assoc, g.2, MonObj.comp_one]⟩
  left_inv g := Subtype.ext (r.hom_inv_id_assoc g.1)
  right_inv g := Subtype.ext (r.inv_hom_id_assoc g.1)

variable (X S) in
/-- Connections along `X` as maps that are `1` on the diagonal. -/
theorem exists_familyEquiv :
    ∃ e : ConnectionAlongFst (SchemeTorsor.trivial G (X ⊗ S)) ≃
        {g : firstOver X ⊗ S ⟶ G // firstDiag X ▷ S ≫ g = 1},
      ∀ γ, (e γ).1 = familyMap γ :=
  ⟨Equiv.ofBijective (fun γ => ⟨familyMap γ, diag_familyMap γ⟩) bijective_familyMap, fun _ => rfl⟩

variable (X) in
/-- Connections as maps that are `1` on the diagonal. -/
theorem exists_connectionEquiv :
    ∃ e : (SchemeTorsor.trivial G X).Connection ≃ {g : firstOver X ⟶ G // firstDiag X ≫ g = 1},
      ∀ γ, (e γ).1 = toMap γ :=
  ⟨Equiv.ofBijective (fun γ => ⟨toMap γ, firstDiag_toMap γ⟩) bijective_toMap, fun _ => rfl⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
theorem coe_mapsEquiv {Y Y' N N' : Over B} (r : N' ≅ N) (q : Y' ≅ Y) (d : Y ⟶ N) (d' : Y' ⟶ N')
    (hd : d' ≫ r.hom = q.hom ≫ d) (g : {g : N' ⟶ G // d' ≫ g = 1}) :
    (mapsEquiv r q d d' hd g : N ⟶ G) = r.inv ≫ g.1 :=
  rfl

/-- For `S` a point, connections along `X` are connections: they have the same maps. -/
theorem exists_equiv_connection :
    ∃ e : ConnectionAlongFst (SchemeTorsor.trivial G (X ⊗ 𝟙_ (Over B))) ≃
        (SchemeTorsor.trivial G X).Connection,
      ∀ γ, (ρ_ (firstOver X)).hom ≫ toMap (e γ) = familyMap γ := by
  obtain ⟨φ, hφ⟩ := exists_familyEquiv (G := G) X (𝟙_ (Over B))
  obtain ⟨ψ, hψ⟩ := exists_connectionEquiv (G := G) X
  let m := mapsEquiv (G := G) (ρ_ (firstOver X)) (ρ_ X) (firstDiag X)
    (firstDiag X ▷ 𝟙_ (Over B)) (rightUnitor_naturality _)
  refine ⟨φ.trans (m.trans ψ.symm), fun γ => ?_⟩
  rw [← hψ, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, coe_mapsEquiv, hφ,
    Iso.hom_inv_id_assoc]

/-- For `X` a point there is one connection along `X`, whatever `S` is: a connection along `X`
identifies nothing along `S`. -/
theorem subsingleton_point :
    Subsingleton (ConnectionAlongFst (SchemeTorsor.trivial G (𝟙_ (Over B) ⊗ S))) := by
  have := isIso_firstDiag_unit (B := B)
  refine ⟨fun γ δ => bijective_familyMap.1 (Subtype.ext ?_)⟩
  change familyMap γ = familyMap δ
  rw [← cancel_epi (firstDiag (𝟙_ (Over B)) ▷ S), diag_familyMap, diag_familyMap]

end Family

section Points

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The point of a map to the group that is `1` on the diagonal, on the trivial bundle. -/
def pointOf (R : CommAlgCat.{u} k) (g : firstOver X ⊗ (algSpec k).obj (op R) ⟶ G)
    (hg : firstDiag X ▷ (algSpec k).obj (op R) ≫ g = 1) : LocalSystemPoint X G :=
  ⟨⟨R, SchemeTorsor.trivial G _⟩, ofFamilyMap g hg⟩

/-- A map `c` to the group over a map of algebras is a map of points exactly by the gauge rule. -/
theorem exists_hom_iff {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    (c : X ⊗ (algSpec k).obj (op R') ⟶ G) (g : firstOver X ⊗ (algSpec k).obj (op R) ⟶ G)
    (hg : firstDiag X ▷ (algSpec k).obj (op R) ≫ g = 1)
    (g' : firstOver X ⊗ (algSpec k).obj (op R') ⟶ G)
    (hg' : firstDiag X ▷ (algSpec k).obj (op R') ≫ g' = 1) :
    (∃ m : pointOf R g hg ⟶ pointOf R' g' hg', m.toBunHom =
        (⟨f, mapBase (X ◁ (algSpec k).map f.op) c⟩ :
          (pointOf R g hg).toBunPoint ⟶ (pointOf R' g' hg').toBunPoint)) ↔
      (firstFst X ▷ _ ≫ c) * g' =
        (firstOver X ◁ (algSpec k).map f.op ≫ g) * (firstSnd X ▷ _ ≫ c) := by
  have key := commutes_iff (X ◁ (algSpec k).map f.op) c
    (firstSnd X ▷ (algSpec k).obj (op R')) (firstFst X ▷ (algSpec k).obj (op R'))
    (firstSnd X ▷ (algSpec k).obj (op R)) (firstFst X ▷ (algSpec k).obj (op R))
    (firstOver X ◁ (algSpec k).map f.op) (whisker_exchange _ _) (whisker_exchange _ _) g' g
  constructor
  · rintro ⟨⟨b, hb⟩, rfl⟩
    exact key.1 hb
  · intro h
    exact ⟨⟨⟨f, mapBase (X ◁ (algSpec k).map f.op) c⟩, key.2 h⟩, rfl⟩

/-- The gauge rule for a map `c` to the group over a map `f` of algebras and the maps `g`, `g'` of
two connections: `p₁^* c * g' = f^* g * p₂^* c`. -/
def IsGauge {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (c : X ⊗ (algSpec k).obj (op R') ⟶ G)
    (g : firstOver X ⊗ (algSpec k).obj (op R) ⟶ G)
    (g' : firstOver X ⊗ (algSpec k).obj (op R') ⟶ G) : Prop :=
  (firstFst X ▷ _ ≫ c) * g' = (firstOver X ◁ (algSpec k).map f.op ≫ g) * (firstSnd X ▷ _ ≫ c)

/-- The maps of points on trivial bundles are the gauge transformations. -/
theorem exists_hom_iff_isGauge {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    (c : X ⊗ (algSpec k).obj (op R') ⟶ G) (g : firstOver X ⊗ (algSpec k).obj (op R) ⟶ G)
    (hg : firstDiag X ▷ (algSpec k).obj (op R) ≫ g = 1)
    (g' : firstOver X ⊗ (algSpec k).obj (op R') ⟶ G)
    (hg' : firstDiag X ▷ (algSpec k).obj (op R') ≫ g' = 1) :
    (∃ m : pointOf R g hg ⟶ pointOf R' g' hg', m.toBunHom =
        (⟨f, mapBase (X ◁ (algSpec k).map f.op) c⟩ :
          (pointOf R g hg).toBunPoint ⟶ (pointOf R' g' hg').toBunPoint)) ↔ IsGauge f c g g' :=
  exists_hom_iff f c g hg g' hg'

/-- Points pull back along maps of algebras: to the inverse image of the map to the group. -/
theorem exists_baseChange {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    (g : firstOver X ⊗ (algSpec k).obj (op R) ⟶ G)
    (hg : firstDiag X ▷ (algSpec k).obj (op R) ≫ g = 1) :
    ∃ hg' : firstDiag X ▷ (algSpec k).obj (op R') ≫
        firstOver X ◁ (algSpec k).map f.op ≫ g = 1,
      ∃ m : pointOf R g hg ⟶ pointOf R' _ hg', m.toBunHom.map = f := by
  have hg' : firstDiag X ▷ (algSpec k).obj (op R') ≫
      firstOver X ◁ (algSpec k).map f.op ≫ g = 1 := by
    rw [← whisker_exchange_assoc, hg, MonObj.comp_one]
  refine ⟨hg', ?_⟩
  obtain ⟨m, hm⟩ := (exists_hom_iff f 1 g hg _ hg').2 (by simp [MonObj.comp_one])
  exact ⟨m, by rw [hm]⟩

/-- The projection to algebras is onto: every algebra is that of a point. -/
theorem toAlgebra_obj_surjective :
    Function.Surjective (LocalSystemPoint.toAlgebra X G).obj :=
  fun R => ⟨pointOf R 1 (MonObj.comp_one _), rfl⟩

/-- The projection to algebras takes a base change to the map of algebras it is taken along. -/
theorem exists_toAlgebra_map {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    (g : firstOver X ⊗ (algSpec k).obj (op R) ⟶ G)
    (hg : firstDiag X ▷ (algSpec k).obj (op R) ≫ g = 1) :
    ∃ (hg' : firstDiag X ▷ (algSpec k).obj (op R') ≫
        firstOver X ◁ (algSpec k).map f.op ≫ g = 1)
      (m : pointOf R g hg ⟶ pointOf R' _ hg'), (LocalSystemPoint.toAlgebra X G).map m = f := by
  obtain ⟨hg', m, hm⟩ := exists_baseChange f g hg
  exact ⟨hg', m, hm⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- **Local systems form a prestack**: every point has an inverse image along every map of
algebras, through which the maps over composites of it factor in one way. -/
theorem exists_inverseImage (A : LocalSystemPoint X G) {S : CommAlgCat.{u} k}
    (f : A.toBunPoint.algebra ⟶ S) :
    ∃ (C : LocalSystemPoint X G) (m : A ⟶ C), (LocalSystemPoint.toAlgebra X G).IsHomLift f m ∧
      ∀ (D : LocalSystemPoint X G) (n : A ⟶ D)
        (g : (LocalSystemPoint.toAlgebra X G).obj C ⟶ (LocalSystemPoint.toAlgebra X G).obj D),
        (LocalSystemPoint.toAlgebra X G).map m ≫ g = (LocalSystemPoint.toAlgebra X G).map n →
          ∃! l : C ⟶ D, (LocalSystemPoint.toAlgebra X G).map l = g ∧ m ≫ l = n := by
  obtain ⟨C, m, hm⟩ := A.exists_lift f
  exact ⟨C, m, hm, fun D n g h => LocalSystemPoint.existsUnique_factor m n g h⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- **The local systems over one algebra form a groupoid**: a map over an isomorphism of algebras
is an isomorphism. -/
theorem isIso_of_isIso_map {A C : LocalSystemPoint X G} (m : A ⟶ C)
    [IsIso ((LocalSystemPoint.toAlgebra X G).map m)] : IsIso m := by
  obtain ⟨l, ⟨hl, h⟩, -⟩ := LocalSystemPoint.existsUnique_factor m (𝟙 A)
    (inv ((LocalSystemPoint.toAlgebra X G).map m)) (by simp)
  obtain ⟨_, -, hu⟩ := LocalSystemPoint.existsUnique_factor m m (𝟙 _) (Category.comp_id _)
  exact ⟨l, h, (hu _ ⟨by simp [hl], by rw [reassoc_of% h]⟩).trans (hu _ ⟨by simp, by simp⟩).symm⟩

end Points

section Multiplicative

variable (k : Type u) [Field k]

/-- The algebra `k` over itself. -/
abbrev ground : CommAlgCat.{u} (CommRingCat.of k) :=
  CommAlgCat.of (CommRingCat.of k) k

/-- The point of the spectrum of the field. -/
def groundPoint : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
    (algSpec (CommRingCat.of k)).obj (op (ground k)) :=
  Over.homMk (𝟙 (Spec (CommRingCat.of k))) (by
    change 𝟙 (Spec (CommRingCat.of k)) ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 _
    rw [Category.id_comp, ← Spec.map_id]
    rfl)

/-- The map of the gauge transform of the trivial connection by the coordinate, in the family
over the field. -/
def familyGauge : firstOver (gm k) ⊗ (algSpec (CommRingCat.of k)).obj (op (ground k)) ⟶ gm k :=
  fst _ _ ≫ gaugeMap k

theorem diag_familyGauge :
    firstDiag (gm k) ▷ (algSpec (CommRingCat.of k)).obj (op (ground k)) ≫ familyGauge k = 1 := by
  rw [familyGauge, whiskerRight_fst_assoc, firstDiag_gaugeMap, MonObj.comp_one]

theorem familyGauge_ne_one : familyGauge k ≠ 1 := by
  intro h
  apply gaugeMap_ne_one k
  have h' := congrArg (lift (𝟙 (firstOver (gm k))) (toUnit _ ≫ groundPoint k) ≫ ·) h
  simpa [familyGauge, MonObj.comp_one] using h'

/-- The trivial local system. -/
def sysOne : LocalSystemPoint (gm k) (gm k) :=
  pointOf (ground k) 1 (MonObj.comp_one _)

/-- The gauge transform of the trivial local system by the coordinate. -/
def sysGauge : LocalSystemPoint (gm k) (gm k) :=
  pointOf (ground k) (familyGauge k) (diag_familyGauge k)

/-- A bundle can have two different connections: points are more than their bundles. -/
theorem exists_two_points :
    ∃ (R : CommAlgCat.{u} (CommRingCat.of k))
      (P : SchemeTorsor (gm k) (gm k ⊗ (algSpec (CommRingCat.of k)).obj (op R))),
      ¬ Subsingleton {A : LocalSystemPoint (gm k) (gm k) // A.toBunPoint = ⟨R, P⟩} := by
  refine ⟨ground k, SchemeTorsor.trivial (gm k) _, fun h => familyGauge_ne_one k ?_⟩
  have e := congrArg Subtype.val
    (h.elim ⟨sysGauge k, rfl⟩ ⟨sysOne k, rfl⟩)
  simp only [sysGauge, sysOne, pointOf, LocalSystemPoint.mk.injEq, heq_eq_eq, true_and] at e
  simpa [familyMap_ofFamilyMap] using congrArg familyMap e

/-- A translation by a map that is not `1` on the diagonal is no connection along the line. -/
theorem not_isIdOnSection_coordinate :
    ¬ IsIdOnSection
      (SchemeTorsor.trivial (gm k) (gm k ⊗ (algSpec (CommRingCat.of k)).obj (op (ground k))))
      (firstDiag (gm k) ▷ _) (firstSnd (gm k) ▷ _) (firstFst (gm k) ▷ _)
      SchemeTorsor.firstDiag_whisker_snd SchemeTorsor.firstDiag_whisker_fst
      (inclIso _ _ (fst _ _ ≫ firstFst (gm k))) := by
  rw [isIdOnSection_iff, whiskerRight_fst_assoc,
    Scheme.diagonalNeighbourhood.firstDiag_firstFst, Category.comp_id]
  intro h
  have h' := congrArg (lift (𝟙 (gm k)) (toUnit _ ≫ groundPoint k) ≫ ·) h
  simp only [lift_fst, MonObj.comp_one] at h'
  apply gaugeMap_ne_one k
  rw [gaugeMap, ← Category.comp_id (firstFst _), ← Category.comp_id (firstSnd _), h',
    MonObj.comp_one, MonObj.comp_one, inv_one, mul_one]

/-- The identification of the fibres of the trivial torsor by the coordinate of the first point. -/
def coordinateIso :=
  inclIso (firstSnd (gm k) ▷ (algSpec (CommRingCat.of k)).obj (op (ground k)))
    (firstFst (gm k) ▷ (algSpec (CommRingCat.of k)).obj (op (ground k)))
    (fst _ _ ≫ firstFst (gm k))

/-- The identification by the coordinate moves the points on the diagonal. -/
theorem not_isIdOnSection_coordinateIso :
    ¬ IsIdOnSection
      (SchemeTorsor.trivial (gm k) (gm k ⊗ (algSpec (CommRingCat.of k)).obj (op (ground k))))
      (firstDiag (gm k) ▷ _) (firstSnd (gm k) ▷ _) (firstFst (gm k) ▷ _)
      SchemeTorsor.firstDiag_whisker_snd SchemeTorsor.firstDiag_whisker_fst (coordinateIso k) :=
  not_isIdOnSection_coordinate k

/-- The identity of the bundle is no map between the two local systems. -/
theorem no_hom_identity :
    ¬ ∃ m : sysGauge k ⟶ sysOne k, m.toBunHom =
      (⟨𝟙 (ground k), mapBase (gm k ◁ (algSpec _).map (𝟙 (ground k)).op) 1⟩ :
        (sysGauge k).toBunPoint ⟶ (sysOne k).toBunPoint) := by
  intro h
  have := (exists_hom_iff (𝟙 (ground k)) 1 _ (diag_familyGauge k) 1 (MonObj.comp_one _)).1 h
  simp [MonObj.comp_one] at this
  exact familyGauge_ne_one k this.symm

/-- The gauge transformation by the coordinate is one. -/
theorem hom_gauge :
    ∃ m : sysGauge k ⟶ sysOne k, m.toBunHom =
      (⟨𝟙 (ground k), mapBase (gm k ◁ (algSpec _).map (𝟙 (ground k)).op) (fst _ _)⟩ :
        (sysGauge k).toBunPoint ⟶ (sysOne k).toBunPoint) := by
  refine (exists_hom_iff (𝟙 (ground k)) _ _ (diag_familyGauge k) 1 (MonObj.comp_one _)).2 ?_
  simp [familyGauge, gaugeMap, MonObj.comp_mul, GrpObj.comp_inv]

end Multiplicative

section Exponents

open Limits AlgebraicGeometry.MultiplicativePoint

variable (k : Type u) [Field k]

attribute [local instance] SplitTorus.globalAlgebra

/-- The difference of the coordinates of the two points has square zero. -/
theorem sq_coordinate_sub :
    (coordinate (firstFst (gm k)) - coordinate (firstSnd (gm k))) ^ 2 = 0 := by
  let X := gm k
  let i := Scheme.diagonalNeighbourhood.ι X.hom 1
  let t := coordinate (𝟙 X)
  let w : Γ(pullback X.hom X.hom, ⊤) :=
    (pullback.fst X.hom X.hom).appTop t - (pullback.snd X.hom X.hom).appTop t
  have : IsAffine (pullback X.hom X.hom) :=
    inferInstanceAs (IsAffine (pullback (Spec.map _) (Spec.map _)))
  have hw : w ∈ (pullback.diagonal X.hom).ker.ideal ⟨⊤, isAffineOpen_top _⟩ := by
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    have h₁ := congrArg (fun f => f.appTop t) (pullback.diagonal_fst X.hom)
    have h₂ := congrArg (fun f => f.appTop t) (pullback.diagonal_snd X.hom)
    exact (map_sub _ _ _).trans (sub_eq_zero.2 (h₁.trans h₂.symm))
  have hw2 : w ^ 2 ∈ i.ker.ideal ⟨⊤, isAffineOpen_top _⟩ := by
    rw [Scheme.diagonalNeighbourhood.ker_ι, Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_mem_pow hw 2
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hw2
  have h : i.appTop w = coordinate (firstFst X) - coordinate (firstSnd X) := map_sub _ _ _
  exact (congrArg (· ^ 2) h).symm.trans ((map_pow _ _ _).symm.trans hw2)

/-- The form `dt / t`: the ratio of the coordinates of the two points, minus one. -/
def logForm : Γ((firstOver (gm k)).left, ⊤) :=
  coordinate (gaugeMap k) - 1

theorem logForm_sq : logForm k * logForm k = 0 := by
  have h : coordinate (gaugeMap k) * coordinate (firstSnd (gm k)) =
      coordinate (firstFst (gm k)) := by
    rw [← coordinate_mul, gaugeMap, inv_mul_cancel_right]
  have h' : logForm k * logForm k * coordinate (firstSnd (gm k)) ^ 2 = 0 := by
    rw [← sq_coordinate_sub k, ← h, logForm]
    ring
  exact ((isUnit_coordinate (firstSnd (gm k))).pow 2).mul_left_eq_zero.1 h'

/-- The functions `(x / y) ^ a = 1 + a dt / t`. -/
def powerUnit : Multiplicative k →* Γ((firstOver (gm k)).left, ⊤)ˣ where
  toFun a :=
    { val := 1 + a.toAdd • logForm k
      inv := 1 - a.toAdd • logForm k
      val_inv := by simp [mul_sub, add_mul, logForm_sq]
      inv_val := by simp [mul_add, sub_mul, logForm_sq] }
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [mul_add, add_mul, logForm_sq, add_smul]; abel)

/-- The maps `(x, y) ↦ (x / y) ^ a` from the first neighbourhood to the multiplicative group. -/
def powerMap : Multiplicative k →* (firstOver (gm k) ⟶ gm k) where
  toFun a := (exists_coordinate_eq (powerUnit k a)).choose
  map_one' := coordinate_injective (by
    rw [(exists_coordinate_eq (powerUnit k 1)).choose_spec, map_one, coordinate_one, Units.val_one])
  map_mul' a b := coordinate_injective (by
    rw [(exists_coordinate_eq (powerUnit k (a * b))).choose_spec, coordinate_mul,
      (exists_coordinate_eq (powerUnit k a)).choose_spec,
      (exists_coordinate_eq (powerUnit k b)).choose_spec, map_mul, Units.val_mul])

theorem coordinate_powerMap (a : Multiplicative k) :
    coordinate (powerMap k a) = 1 + a.toAdd • logForm k :=
  (exists_coordinate_eq (powerUnit k a)).choose_spec

theorem powerMap_one : powerMap k (.ofAdd 1) = gaugeMap k :=
  coordinate_injective (by simp [coordinate_powerMap, logForm])

theorem diag_powerMap (a : Multiplicative k) : firstDiag (gm k) ≫ powerMap k a = 1 := by
  refine coordinate_injective ?_
  have h : (firstDiag (gm k)).left.appTop (logForm k) = 0 := by
    refine (map_sub _ _ _).trans ?_
    rw [← coordinate_comp, firstDiag_gaugeMap, coordinate_one, map_one, sub_self]
  rw [coordinate_comp, coordinate_powerMap, coordinate_one, map_add, map_one, Algebra.smul_def,
    map_mul, h, mul_zero, add_zero]

open LaurentPolynomial in
/-- The units of the Laurent polynomials over a field are monomials. -/
theorem exists_eq_C_mul_T {f : k[T;T⁻¹]} (hf : IsUnit f) : ∃ a n, IsUnit a ∧ f = C a * T n := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  obtain ⟨m, f', hf'⟩ := exists_T_pow f
  obtain ⟨n, g', hg'⟩ := exists_T_pow g
  have h : f' * g' = Polynomial.X ^ (m + n) := Polynomial.toLaurent_injective (by
    rw [map_mul, hf', hg', Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    linear_combination T m * T n * hg)
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X _).1 ⟨g', h.symm⟩
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.1 u⁻¹.isUnit
  refine ⟨a, i - m, ha, ?_⟩
  have h' : f' = Polynomial.C a * Polynomial.X ^ i := by
    rw [hau, ← hu, mul_comm f', Units.inv_mul_cancel_left]
  rw [h', Polynomial.toLaurent_C_mul_X_pow] at hf'
  rw [T_sub, ← mul_assoc, hf', mul_T_assoc, add_neg_cancel, T_zero, mul_one]

/-- A map from the multiplicative group to itself is a constant times a power. -/
theorem exists_eq_mul_zpow (c : gm k ⟶ gm k) :
    ∃ (s : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ gm k) (n : ℤ),
      c = (toUnit _ ≫ s) * 𝟙 (gm k) ^ n := by
  let r : LaurentPolynomial k ≃+* Γ((gm k).left, ⊤) :=
    (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).symm.commRingCatIsoToRingEquiv
  have h₁ : coordinate (𝟙 (gm k)) = r (LaurentPolynomial.T 1) := rfl
  have hT : ∀ n : ℤ, coordinate (𝟙 (gm k) ^ n) = r (LaurentPolynomial.T n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [coordinate_one]
    | succ i hi =>
      rw [zpow_add_one, coordinate_mul, hi, h₁, ← map_mul, ← LaurentPolynomial.T_add]
    | pred i hi =>
      refine (isUnit_coordinate (𝟙 (gm k))).mul_right_cancel ?_
      rw [← coordinate_mul, ← zpow_add_one, sub_add_cancel, hi, h₁, ← map_mul,
        ← LaurentPolynomial.T_add, sub_add_cancel]
  obtain ⟨a, n, ha, hf⟩ := exists_eq_C_mul_T k ((isUnit_coordinate c).map r.symm)
  obtain ⟨s, hs⟩ := exists_coordinate_eq (Z := 𝟙_ (Over (Spec (CommRingCat.of k))))
    (Units.map (algebraMap k _).toMonoidHom ha.unit)
  have hr : r (LaurentPolynomial.C a) = (toUnit (gm k)).left.appTop (coordinate s) := by
    rw [hs]
    have h₁ := congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))
    have h₂ := congrArg (fun f => f.appTop ((Scheme.ΓSpecIso (.of k)).inv a))
      (Over.w (toUnit (gm k)))
    exact h₁.trans h₂.symm
  refine ⟨s, n, coordinate_injective ?_⟩
  rw [coordinate_mul, hT, coordinate_comp, ← hr, ← map_mul, ← hf, r.apply_symm_apply]

theorem mul_comm_points {Z : Over (Spec (CommRingCat.of k))} (g g' : Z ⟶ gm k) : g * g' = g' * g :=
  coordinate_injective (by rw [coordinate_mul, coordinate_mul, mul_comm])

theorem powerMap_intCast (n : ℤ) :
    powerMap k (.ofAdd (n : k)) = firstFst (gm k) ^ n * (firstSnd (gm k) ^ n)⁻¹ := by
  rw [show Multiplicative.ofAdd (n : k) = .ofAdd (1 : k) ^ n by rw [← ofAdd_zsmul]; simp, map_zpow,
    powerMap_one, gaugeMap, Commute.mul_zpow (mul_comm_points k _ _), inv_zpow]

theorem powerMap_injective : Function.Injective (powerMap k) := fun a b h => by
  by_contra hab
  have h₁ := congrArg coordinate h
  rw [coordinate_powerMap, coordinate_powerMap, add_right_inj, ← sub_eq_zero, ← sub_smul] at h₁
  have h₂ : logForm k = 0 :=
    (smul_eq_zero_iff_right (sub_ne_zero.2 fun e => hab (Multiplicative.toAdd.injective e))).1 h₁
  exact gaugeMap_ne_one k (coordinate_injective (by rw [coordinate_one]; exact sub_eq_zero.1 h₂))

/-- The gauge rule for the powers: the gauge transformation by `t ^ n` changes the exponent by
`n`. -/
theorem gauge_iff_sub (a b : k) (n : ℤ) :
    firstFst (gm k) ^ n * powerMap k (.ofAdd b) = powerMap k (.ofAdd a) * firstSnd (gm k) ^ n ↔
      a - b = n := by
  rw [← mul_inv_eq_iff_eq_mul, mul_comm_points k (_ ^ n), mul_assoc, ← powerMap_intCast, ← map_mul,
    (powerMap_injective k).eq_iff, ← ofAdd_add, Multiplicative.ofAdd.injective.eq_iff,
    sub_eq_iff_eq_add', eq_comm]

theorem diag_fst_powerMap (a : k) : firstDiag (gm k) ▷ (algSpec (CommRingCat.of k)).obj
    (op (ground k)) ≫ fst _ _ ≫ powerMap k (.ofAdd a) = 1 := by
  rw [whiskerRight_fst_assoc, diag_powerMap, MonObj.comp_one]

/-- The rank-one local system `t ^ a` on the multiplicative group. -/
def sysPower (a : k) : LocalSystemPoint (gm k) (gm k) :=
  pointOf (ground k) (fst _ _ ≫ powerMap k (.ofAdd a)) (diag_fst_powerMap k a)

/-- **The local systems `t ^ a` and `t ^ b` are isomorphic exactly if `a - b` is an integer.** -/
theorem nonempty_hom_sysPower_iff (a b : k) :
    Nonempty (sysPower k a ⟶ sysPower k b) ↔ ∃ n : ℤ, a - b = n := by
  constructor
  · rintro ⟨m⟩
    let f : ground k ⟶ ground k := m.toBunHom.map
    obtain ⟨c, hc⟩ := exists_eq_mapBase (G := gm k) (f := gm k ◁ (algSpec _).map f.op)
      m.toBunHom.torsor
    have key := (exists_hom_iff f c (fst _ _ ≫ powerMap k (.ofAdd a)) (diag_fst_powerMap k a)
      (fst _ _ ≫ powerMap k (.ofAdd b)) (diag_fst_powerMap k b)).1
      ⟨m, BunPoint.Hom.ext rfl (congrArg MapOver.hom hc)⟩
    obtain ⟨s, n, h⟩ := exists_eq_mul_zpow k (lift (𝟙 _) (toUnit _ ≫ groundPoint k) ≫ c)
    refine ⟨n, (gauge_iff_sub k a b n).1 ?_⟩
    have hp : ∀ q : firstOver (gm k) ⟶ gm k, lift (𝟙 _) (toUnit _ ≫ groundPoint k) ≫ q ▷ _ ≫ c =
        (toUnit _ ≫ s) * q ^ n := fun q => by
      have e : lift (𝟙 _) (toUnit _ ≫ groundPoint k) ≫ q ▷ _ =
          q ≫ lift (𝟙 _) (toUnit _ ≫ groundPoint k) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [reassoc_of% e, h, MonObj.comp_mul, GrpObj.comp_zpow, Category.comp_id, comp_toUnit_assoc]
    have h' := congrArg (lift (𝟙 _) (toUnit _ ≫ groundPoint k) ≫ ·) key
    simp only [MonObj.comp_mul, hp, whiskerLeft_fst_assoc, lift_fst_assoc, Category.id_comp] at h'
    rw [mul_assoc, mul_comm_points k (powerMap k _), mul_assoc] at h'
    exact (mul_left_cancel h').trans (mul_comm_points k _ _)
  · rintro ⟨n, hn⟩
    obtain ⟨m, -⟩ := (exists_hom_iff (𝟙 (ground k)) (fst _ _ ≫ 𝟙 (gm k) ^ n)
      _ (diag_fst_powerMap k a) _ (diag_fst_powerMap k b)).2 (by
        rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, whiskerLeft_fst_assoc,
          ← MonObj.comp_mul, ← MonObj.comp_mul, GrpObj.comp_zpow, GrpObj.comp_zpow,
          Category.comp_id, Category.comp_id, (gauge_iff_sub k a b n).2 hn])
    exact ⟨m⟩

end Exponents

section DeRham

open DeRhamCrystal

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- Maps of torsors that commute with the identifications of points commute with the
identifications of inverse images. -/
theorem commutes_of_pointAlong {Y Y' N N' : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y} (m : MapOver f Q P) {p₂' p₁' : N' ⟶ Y'} {p₂ p₁ : N ⟶ Y}
    (g : N' ⟶ N) (w₂ : g ≫ p₂ = p₂' ≫ f) (w₁ : g ≫ p₁ = p₁' ≫ f)
    (e' : Q.pullback p₂' ≅ Q.pullback p₁') (e : P.pullback p₂ ≅ P.pullback p₁)
    (h : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N') (q : _ ⟶ Q.tot)
      (hq : q ≫ Q.proj = c ≫ p₂') (hq'), pointAlong e' c q hq ≫ m.hom =
        pointAlong e (c ≫ g) (q ≫ m.hom) hq') : m.Commutes g w₂ w₁ e' e := by
  refine (P.isPullback_pullbackFst p₁).hom_ext (hom_ext_affinePoints fun T _ _ q => ?_) (by simp)
  have hq : (q ≫ Q.pullbackFst p₂') ≫ Q.proj = (q ≫ (Q.pullback p₂').proj) ≫ p₂' := by
    simp [SchemeTorsor.pullbackFst_proj]
  have hq' : ((q ≫ Q.pullbackFst p₂') ≫ m.hom) ≫ P.proj =
      ((q ≫ (Q.pullback p₂').proj) ≫ g) ≫ p₂ := by
    rw [Category.assoc, m.isPullback.w, ← Category.assoc, hq, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, w₂]
  have e₁ : (Q.isPullback_pullbackFst p₂').lift _ _ hq = q :=
    (Q.isPullback_pullbackFst p₂').hom_ext (by simp) (by simp)
  have e₂ : (P.isPullback_pullbackFst p₂).lift _ _ hq' = q ≫ (m.pulledBack p₂' p₂ g w₂).hom :=
    (P.isPullback_pullbackFst p₂).hom_ext (by simp) (by simp)
  have key := h _ _ hq hq'
  rw [pointAlong, pointAlong, e₁, e₂] at key
  simpa using key

/-- An identification of inverse images is determined by the points that it identifies. -/
theorem iso_ext {Y N : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y} {p₂ p₁ : N ⟶ Y}
    {e e' : P.pullback p₂ ≅ P.pullback p₁} (h : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N) (q : _ ⟶ P.tot)
      (hq : q ≫ P.proj = c ≫ p₂), pointAlong e c q hq = pointAlong e' c q hq) : e = e' := by
  have key := commutes_of_pointAlong (MapOver.idMap P rfl) (𝟙 N) (p₂ := p₂) (p₁ := p₁) (by simp)
    (by simp) e e' fun c q hq hq' => (Category.comp_id _).trans ((h c q hq).trans
      (SchemeTorsor.pointAlong_congr _ _ _ _ (Category.comp_id _).symm (Category.comp_id _).symm))
  rw [MapOver.Commutes, MapOver.pulledBack_idMap _ rfl _ rfl, MapOver.pulledBack_idMap _ rfl _ rfl,
    Category.comp_id, Category.id_comp] at key
  exact Iso.ext (SchemeTorsor.Hom.ext key)

/-- The map from an algebra to its quotient by the nilpotent elements. -/
abbrev toReduced (T : CommAlgCat.{u} (CommRingCat.of k)) :
    T ⟶ CommAlgCat.of (CommRingCat.of k) (T ⧸ nilradical T) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ (CommRingCat.of k) (nilradical T))

/-- Two `T`-points of `X × S` with the same image in the product of the de Rham space of `X`
with `S`: their points of `S` are equal, and their points of `X` are equal modulo nilpotents. -/
def SameImage {S : Over (Spec (CommRingCat.of k))} {T : CommAlgCat.{u} (CommRingCat.of k)}
    (a b : (algSpec (CommRingCat.of k)).obj (op T) ⟶ X ⊗ S) : Prop :=
  (algSpec _).map (toReduced T).op ≫ a ≫ fst X S = (algSpec _).map (toReduced T).op ≫ b ≫ fst X S ∧
    a ≫ snd X S = b ≫ snd X S

/-- A descent datum on a bundle on `X × Spec R` along the map to the product of the de Rham space
of `X` with `Spec R`: its points over two points with the same image are identified. -/
structure DescentDatum (A : BunPoint X G) where
  /-- The point over `b` identified with `p`. -/
  map {T : CommAlgCat.{u} (CommRingCat.of k)} (p : (algSpec _).obj (op T) ⟶ A.torsor.tot)
    (b : (algSpec _).obj (op T) ⟶ X ⊗ (algSpec _).obj (op A.algebra)) :
    SameImage (p ≫ A.torsor.proj) b → ((algSpec _).obj (op T) ⟶ A.torsor.tot)
  /-- It lies over `b`. -/
  map_proj {T} (p : (algSpec _).obj (op T) ⟶ _) (b h) : map p b h ≫ A.torsor.proj = b
  /-- It is functorial in the test algebra. -/
  comp_map {T T'} (f : T ⟶ T') (p : (algSpec _).obj (op T) ⟶ _) (b h h') :
    (algSpec _).map f.op ≫ map p b h =
      map ((algSpec _).map f.op ≫ p) ((algSpec _).map f.op ≫ b) h'
  /-- Over one point nothing moves. -/
  map_self {T} (p : (algSpec _).obj (op T) ⟶ _) (h) : map p (p ≫ A.torsor.proj) h = p
  /-- The cocycle condition. -/
  map_map {T} (p : (algSpec _).obj (op T) ⟶ _) (b b' h h' h'') :
    map (map p b h) b' h' = map p b' h''
  /-- It commutes with the action of the group. -/
  map_act {T} (p : (algSpec _).obj (op T) ⟶ _) (g : _ ⟶ G) (b h h') :
    map (lift p g ≫ A.torsor.act) b h' = lift (map p b h) g ≫ A.torsor.act

/-- A descent datum is a transport along pairs of points with the same image that commutes with the
action. -/
theorem exists_transportEquiv (A : BunPoint X G) :
    ∃ e : DescentDatum A ≃ {τ : Transport A.torsor.proj fun T _ _ a b => IsParameterClose T a b //
        ∀ {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ _)
          (g : _ ⟶ G) (b) (h : IsParameterClose T (p ≫ A.torsor.proj) b) (h'),
          τ.map (lift p g ≫ A.torsor.act) b h' = lift (τ.map p b h) g ≫ A.torsor.act},
      ∀ D {T : CommAlgCat.{u} (CommRingCat.of k)} (p : (algSpec _).obj (op T) ⟶ A.torsor.tot) b h,
        (e D).1.map p b h = D.map p b h :=
  ⟨{ toFun := fun D => ⟨{
        map := fun {T} _ _ p b h => D.map (T := .of _ T) p b h
        map_proj := fun {T} _ _ p b h => D.map_proj (T := .of _ T) p b h
        comp_map := fun {T T'} _ _ _ _ φ p b h h' =>
          D.comp_map (T := .of _ T) (T' := .of _ T') (CommAlgCat.ofHom φ) p b h h'
        map_self := fun {T} _ _ p h => D.map_self (T := .of _ T) p h
        map_map := fun {T} _ _ p b b' h h' h'' => D.map_map (T := .of _ T) p b b' h h' h'' },
      fun {T} _ _ p g b h h' => D.map_act (T := .of _ T) p g b h h'⟩
     invFun := fun τ => {
        map := fun p b h => τ.1.map p b h
        map_proj := fun p b h => τ.1.map_proj p b h
        comp_map := fun f p b h h' => τ.1.comp_map f.hom p b h h'
        map_self := fun p h => τ.1.map_self p h
        map_map := fun p b b' h h' h'' => τ.1.map_map p b b' h h' h''
        map_act := fun p g b h h' => τ.2 p g b h h' }
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ _ _ _ => rfl⟩

variable [IsSeparated X.hom]

/-- A descent datum restricts to a connection if it moves the points over the first neighbourhood of
the diagonal as the connection does. -/
def DescentDatum.RestrictsTo {A : BunPoint X G} (D : DescentDatum A)
    (C : A.torsor.ConnectionAlongFst) : Prop :=
  ∀ {T : CommAlgCat.{u} (CommRingCat.of k)}
    (p : (algSpec _).obj (op T) ⟶ (A.torsor.pullback (firstSnd X ▷ _)).tot) (h),
    D.map (p ≫ A.torsor.pullbackFst _) ((p ≫ (A.torsor.pullback _).proj) ≫ firstFst X ▷ _) h =
      p ≫ C.iso.hom.hom ≫ A.torsor.pullbackFst _

/-- The point that an identification of inverse images carries along. -/
theorem pointAlong_eq {T Y N : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y}
    {q₂ q₁ : N ⟶ Y} (e : P.pullback q₂ ≅ P.pullback q₁) (p : T ⟶ (P.pullback q₂).tot) (hp) :
    pointAlong e (p ≫ (P.pullback q₂).proj) (p ≫ P.pullbackFst q₂) hp =
      p ≫ e.hom.hom ≫ P.pullbackFst q₁ := by
  rw [pointAlong]
  congr 1
  exact (P.isPullback_pullbackFst q₂).hom_ext (by simp) (by simp)

theorem restrictsTo_iff {A : BunPoint X G} {D : DescentDatum A} {C : A.torsor.ConnectionAlongFst} :
    D.RestrictsTo C ↔ ∀ {T : CommAlgCat.{u} (CommRingCat.of k)}
      (c : (algSpec _).obj (op T) ⟶ firstOver X ⊗ (algSpec _).obj (op A.algebra)) p hp h,
      D.map p (c ≫ firstFst X ▷ _) h = pointAlong C.iso c p hp := by
  constructor
  · intro H T c p hp h
    obtain ⟨q, rfl, rfl⟩ : ∃ q : _ ⟶ (A.torsor.pullback (firstSnd X ▷ _)).tot,
        q ≫ A.torsor.pullbackFst _ = p ∧ q ≫ (A.torsor.pullback _).proj = c :=
      ⟨(A.torsor.isPullback_pullbackFst _).lift p c hp, by simp, by simp⟩
    exact (H q h).trans (pointAlong_eq _ q hp).symm
  · intro H T p h
    exact (H _ _ (by simp [SchemeTorsor.pullbackFst_proj]) h).trans (pointAlong_eq _ p _)

/-- A transport is that of at most one connection. -/
theorem connection_eq {R : CommAlgCat.{u} k} {P : SchemeTorsor G (X ⊗ parameters R)}
    {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b} {C D : P.ConnectionAlongFst}
    (hC : τ.ExtendsConnection C) (hD : τ.ExtendsConnection D) : C = D :=
  ConnectionAlongFst.ext (iso_ext fun c q hq =>
    have h := hq ▸ IsParameterClose.of_firstOver c
    (hC c q hq h).symm.trans (hD c q hq h))

variable [Algebra ℚ k] [IsAffineHom G.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- **Local systems are bundles on the product of `Spec R` with the de Rham space of `X`**: over a
ring that contains the rational numbers the local systems on a bundle are its descent data. -/
theorem exists_descentEquiv (A : BunPoint X G) :
    ∃ e : {B : LocalSystemPoint X G // B.toBunPoint = A} ≃ DescentDatum A,
      ∀ C, (e ⟨⟨A, C⟩, rfl⟩).RestrictsTo C := by
  obtain ⟨t, ht⟩ := exists_transportEquiv A
  choose τ hτ using fun C : A.torsor.ConnectionAlongFst => exists_parameterTransport C
  let e₁ : {B : LocalSystemPoint X G // B.toBunPoint = A} ≃ A.torsor.ConnectionAlongFst :=
    { toFun := fun B => B.2 ▸ B.1.connection
      invFun := fun C => ⟨⟨A, C⟩, rfl⟩
      left_inv := by rintro ⟨⟨A, C⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
  let f : A.torsor.ConnectionAlongFst → DescentDatum A := fun C =>
    t.symm ⟨τ C, fun p g b h h' => Transport.map_act_parameter (hτ C) p g b h h'⟩
  have hf₁ : ∀ C, (t (f C)).1 = τ C := fun C => by rw [t.apply_symm_apply]
  have hf : Function.Bijective f := by
    refine ⟨fun C D h => ?_, fun D => ?_⟩
    · have h' : τ C = τ D := by rw [← hf₁, ← hf₁, h]
      exact connection_eq (hτ C) (h' ▸ hτ D)
    · obtain ⟨C, hC⟩ := Transport.exists_extendsConnection (t D).2
      refine ⟨C, t.injective (Subtype.ext ?_)⟩
      rw [hf₁]
      exact Transport.eq_of_extendsConnection (hτ C) hC
  refine ⟨e₁.trans (.ofBijective f hf), fun C => restrictsTo_iff.2 fun {T} c p hp h => ?_⟩
  have h₁ : (t (f C)).1.ExtendsConnection C := by rw [hf₁]; exact hτ C
  exact (ht (f C) p _ h).symm.trans (h₁ (T := T) c p hp h)

/-- **Maps of local systems are maps of these bundles**: a map of bundles is one of local systems
exactly if it commutes with the descent data. -/
theorem exists_hom_iff_descent {A C : LocalSystemPoint X G} (m : A.toBunPoint ⟶ C.toBunPoint)
    {D : DescentDatum A.toBunPoint} {E : DescentDatum C.toBunPoint}
    (hD : D.RestrictsTo A.connection) (hE : E.RestrictsTo C.connection) :
    (∃ n : A ⟶ C, n.toBunHom = m) ↔
      ∀ {T : CommAlgCat.{u} (CommRingCat.of k)}
        (p : (algSpec _).obj (op T) ⟶ C.toBunPoint.torsor.tot) (b h h'),
        D.map (p ≫ m.torsor.hom) (b ≫ X ◁ (algSpec _).map m.map.op) h' =
          E.map p b h ≫ m.torsor.hom := by
  obtain ⟨t, ht⟩ := exists_transportEquiv A.toBunPoint
  obtain ⟨s, hs⟩ := exists_transportEquiv C.toBunPoint
  have hτ : (t D).1.ExtendsConnection A.connection := fun {T} _ _ c p hp h =>
    (ht D (T := .of _ T) p _ h).trans (restrictsTo_iff.1 hD (T := .of _ T) c p hp h)
  have hσ : (s E).1.ExtendsConnection C.connection := fun {T} _ _ c p hp h =>
    (hs E (T := .of _ T) p _ h).trans (restrictsTo_iff.1 hE (T := .of _ T) c p hp h)
  constructor
  · rintro ⟨⟨m, hm⟩, rfl⟩ T p b h h'
    rw [← ht, ← hs]
    exact Transport.map_mapOver_parameter hτ m.torsor hσ hm p b h h'
  · intro H
    refine ⟨⟨m, commutes_of_pointAlong m.torsor _ _ _ _ _ fun {T} _ _ c q hq hq' => ?_⟩, rfl⟩
    have h := hq ▸ IsParameterClose.of_firstOver c
    have h' := hq' ▸ IsParameterClose.of_firstOver (c ≫ firstOver X ◁ (algSpec _).map m.map.op)
    have e : (c ≫ firstFst X ▷ _) ≫ X ◁ (algSpec (CommRingCat.of k)).map m.map.op =
        (c ≫ firstOver X ◁ (algSpec _).map m.map.op) ≫ firstFst X ▷ _ := by
      rw [Category.assoc, Category.assoc, whisker_exchange]
    have H' := H (T := .of _ T) q _ h (e ▸ h')
    rw [← ht, ← hs] at H'
    exact (congrArg (· ≫ m.torsor.hom) (hσ c q hq h)).symm.trans (H'.symm.trans
      (((t D).1.map_congr rfl e).trans (hτ _ _ hq' h')))

omit [IsSeparated X.hom] [Algebra ℚ k] [IsAffineHom G.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- A map of bundles commutes with descent data. -/
def DescentDatum.Commutes {A C : BunPoint X G} (D : DescentDatum A) (E : DescentDatum C)
    (m : A ⟶ C) : Prop :=
  ∀ {T : CommAlgCat.{u} (CommRingCat.of k)} (p : (algSpec _).obj (op T) ⟶ C.torsor.tot) (b h h'),
    D.map (p ≫ m.torsor.hom) (b ≫ X ◁ (algSpec _).map m.map.op) h' = E.map p b h ≫ m.torsor.hom

/-- A map of bundles is one of local systems exactly if it commutes with their descent data. -/
theorem exists_hom_iff_commutes {A C : LocalSystemPoint X G} (m : A.toBunPoint ⟶ C.toBunPoint)
    {D : DescentDatum A.toBunPoint} {E : DescentDatum C.toBunPoint}
    (hD : D.RestrictsTo A.connection) (hE : E.RestrictsTo C.connection) :
    (∃ n : A ⟶ C, n.toBunHom = m) ↔ D.Commutes E m :=
  exists_hom_iff_descent m hD hE

end DeRham

end ClassicalLanglands.ConnectionFamilySanity

end
