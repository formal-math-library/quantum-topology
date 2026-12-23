/-
The presheaf of maps between two objects of a stack over one base.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineTest

/-!
# The presheaf of isomorphisms of two objects of a stack

For two objects `a`, `b` of a stack over one scheme `T` over `B` the maps of the restrictions of
`a` to schemes `Y` over `T` into `b` form a Zariski sheaf on schemes over `T`. A pair of maps
`a ← c → b` gives a section of it over every scheme mapping to the base of `c`.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace CategoryTheory.Functor.StackCriterion

variable {B : Scheme.{u}}

/-- A scheme over the scheme of `T`, as a scheme over `B`. -/
abbrev testBase (T : Over B) (Y : Over T.left) : Over B := Over.mk (Y.hom ≫ T.hom)

/-- The map of a scheme over `T` to `T`. -/
def testMap (T : Over B) (Y : Over T.left) : testBase T Y ⟶ T := Over.homMk Y.hom rfl

/-- A map of schemes over `T`, as a map over `B`. -/
def testHom (T : Over B) {Y Y' : Over T.left} (e : Y' ⟶ Y) : testBase T Y' ⟶ testBase T Y :=
  Over.homMk e.left (by simp)

/-- Maps of schemes over `T` commute with the maps to `T`. -/
@[reassoc (attr := simp)]
theorem testHom_comp_testMap (T : Over B) {Y Y' : Over T.left} (e : Y' ⟶ Y) :
    testHom T e ≫ testMap T Y = testMap T Y' :=
  Over.OverMorphism.ext (Over.w e)

/-- The identity. -/
@[simp]
theorem testHom_id (T : Over B) (Y : Over T.left) : testHom T (𝟙 Y) = 𝟙 _ :=
  Over.OverMorphism.ext rfl

/-- Composition. -/
theorem testHom_comp (T : Over B) {Y Y' Y'' : Over T.left} (e : Y'' ⟶ Y') (e' : Y' ⟶ Y) :
    testHom T (e ≫ e') = testHom T e ≫ testHom T e' :=
  Over.OverMorphism.ext rfl

/-- The map of schemes of an isomorphism over `B` is an isomorphism. -/
instance isIso_left_eqToHom {X Y : Over B} (e : X = Y) : IsIso (eqToHom e).left :=
  inferInstanceAs (IsIso ((Over.forget B).map (eqToHom e)))

variable {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B} [p.IsFiberedInGroupoids]

/-- The restriction of an object to a scheme over its base. -/
abbrev testObj (a : 𝒳) (Y : Over (p.obj a).left) : 𝒳 := restrict p a (testMap (p.obj a) Y)

/-- The map between restrictions. -/
def testObjMap (a : 𝒳) {Y Y' : Over (p.obj a).left} (e : Y' ⟶ Y) :
    testObj (p := p) a Y' ⟶ testObj (p := p) a Y :=
  toRestrict (restrictMap p a _) (eqToHom (restrict_obj p a _) ≫ testHom _ e) (by simp)

/-- The base of the map between restrictions. -/
theorem map_testObjMap (a : 𝒳) {Y Y' : Over (p.obj a).left} (e : Y' ⟶ Y) :
    p.map (testObjMap (p := p) a e) =
      eqToHom (restrict_obj p a _) ≫ testHom _ e ≫ eqToHom (restrict_obj p a _).symm := by
  simp [testObjMap]

/-- The map between restrictions commutes with the maps to the object. -/
@[reassoc (attr := simp)]
theorem testObjMap_comp (a : 𝒳) {Y Y' : Over (p.obj a).left} (e : Y' ⟶ Y) :
    testObjMap (p := p) a e ≫ restrictMap p a _ = restrictMap p a _ :=
  toRestrict_comp _ _ _

variable (p) in
/-- The presheaf of maps from the restrictions of `a` to `b` over the given maps of bases. -/
def isomPresheaf (a b : 𝒳) (h : p.obj a = p.obj b) : (Over (p.obj a).left)ᵒᵖ ⥤ Type u where
  obj Y := {φ : testObj (p := p) a Y.unop ⟶ b //
    p.map φ = eqToHom (restrict_obj p a _) ≫ testMap _ Y.unop ≫ eqToHom h}
  map {Y Y'} e := ↾fun φ ↦ ⟨testObjMap a e.unop ≫ φ.1, by
    simp [φ.2, map_testObjMap]⟩
  map_id Y := by
    apply ConcreteCategory.hom_ext
    intro φ
    refine Subtype.ext ?_
    have : testObjMap (p := p) a (𝟙 Y).unop = 𝟙 _ :=
      restrict_hom_ext (by simp [map_testObjMap]) (by simp)
    change testObjMap a (𝟙 Y).unop ≫ φ.1 = φ.1
    rw [this, Category.id_comp]
  map_comp {Y Y' Y''} e e' := by
    apply ConcreteCategory.hom_ext
    intro φ
    refine Subtype.ext ?_
    have : testObjMap (p := p) a (e ≫ e').unop = testObjMap a e'.unop ≫ testObjMap a e.unop :=
      restrict_hom_ext (by simp [map_testObjMap, testHom_comp]) (by simp)
    change testObjMap a (e ≫ e').unop ≫ φ.1 = testObjMap a e'.unop ≫ testObjMap a e.unop ≫ φ.1
    rw [this, Category.assoc]

variable {a b : 𝒳} {h : p.obj a = p.obj b}

/-- The value of a restriction. -/
theorem isomPresheaf_map {Y Y' : (Over (p.obj a).left)ᵒᵖ} (e : Y ⟶ Y')
    (φ : (isomPresheaf p a b h).obj Y) :
    ((isomPresheaf p a b h).map e φ).1 = testObjMap a e.unop ≫ φ.1 := rfl

variable {c : 𝒳} {φ : c ⟶ a} {ψ : c ⟶ b}

/-- The section given by a pair of maps and a map into their source. -/
def pairSection (hc : p.map φ ≫ eqToHom h = p.map ψ) {Y : Over (p.obj a).left}
    (v : testBase (p.obj a) Y ⟶ p.obj c) (hv : v ≫ p.map φ = testMap _ Y) :
    (isomPresheaf p a b h).obj (op Y) :=
  ⟨(existsUnique_lift φ (restrictMap p a (testMap _ Y)) (eqToHom (restrict_obj p a _) ≫ v)
    (by simp [hv])).choose ≫ ψ, by
    rw [Functor.map_comp, (existsUnique_lift φ (restrictMap p a (testMap _ Y))
      (eqToHom (restrict_obj p a _) ≫ v) (by simp [hv])).choose_spec.1.1, ← hc]
    simp [reassoc_of% hv]⟩

/-- Every factorisation computes the section. -/
theorem pairSection_eq (hc : p.map φ ≫ eqToHom h = p.map ψ) {Y : Over (p.obj a).left}
    {v : testBase (p.obj a) Y ⟶ p.obj c} {hv : v ≫ p.map φ = testMap _ Y}
    (χ : testObj (p := p) a Y ⟶ c) (h₁ : p.map χ = eqToHom (restrict_obj p a _) ≫ v)
    (h₂ : χ ≫ φ = restrictMap p a _) : (pairSection hc v hv).1 = χ ≫ ψ :=
  congrArg (· ≫ ψ) ((existsUnique_lift φ (restrictMap p a (testMap _ Y))
    (eqToHom (restrict_obj p a _) ≫ v) (by simp [hv])).choose_spec.2 χ ⟨h₁, h₂⟩).symm

/-- Sections of pairs restrict. -/
theorem isomPresheaf_map_pairSection (hc : p.map φ ≫ eqToHom h = p.map ψ)
    {Y Y' : Over (p.obj a).left} (e : Y' ⟶ Y) (v : testBase (p.obj a) Y ⟶ p.obj c)
    (hv : v ≫ p.map φ = testMap _ Y) :
    (isomPresheaf p a b h).map e.op (pairSection hc v hv) =
      pairSection hc (testHom _ e ≫ v) (by simp [hv]) := by
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := existsUnique_lift φ (restrictMap p a (testMap _ Y))
    (eqToHom (restrict_obj p a _) ≫ v) (by simp [hv])
  refine Subtype.ext ?_
  rw [isomPresheaf_map, pairSection_eq hc χ h₁ h₂,
    pairSection_eq hc (testObjMap a e ≫ χ) (by simp [map_testObjMap, h₁]) (by simp [h₂]),
    Category.assoc]
  rfl

/-- If pairs of maps from objects over schemes over `Y` factor uniquely through `(φ, ψ)`, sections
over `Y` are the same as maps to the base of `c`. -/
theorem pairSection_bijective (hc : p.map φ ≫ eqToHom h = p.map ψ) (Y : Over (p.obj a).left)
    (hu : ∀ (φ' : testObj (p := p) a Y ⟶ a) (ψ' : testObj (p := p) a Y ⟶ b),
      p.map φ' = eqToHom (restrict_obj p a _) ≫ testMap _ Y →
      p.map φ' ≫ eqToHom h = p.map ψ' → ∃! χ : testObj (p := p) a Y ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ') :
    Function.Bijective fun v : {v : testBase (p.obj a) Y ⟶ p.obj c // v ≫ p.map φ = testMap _ Y} ↦
      pairSection hc v.1 v.2 := by
  refine ⟨fun v v' e ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := existsUnique_lift φ (restrictMap p a (testMap _ Y))
      (eqToHom (restrict_obj p a _) ≫ v.1) (by simp [v.2])
    obtain ⟨χ', ⟨h₁', h₂'⟩, -⟩ := existsUnique_lift φ (restrictMap p a (testMap _ Y))
      (eqToHom (restrict_obj p a _) ≫ v'.1) (by simp [v'.2])
    have e' : χ ≫ ψ = χ' ≫ ψ := by
      rw [← pairSection_eq hc χ h₁ h₂ (hv := v.2), ← pairSection_eq hc χ' h₁' h₂' (hv := v'.2)]
      exact congrArg Subtype.val e
    have : χ = χ' := (hu _ (χ ≫ ψ) (map_restrictMap p a _)
      (by rw [← h₂, Functor.map_comp, Functor.map_comp, Category.assoc, hc])).unique
      ⟨h₂, rfl⟩ ⟨h₂', e'.symm⟩
    subst this
    exact Subtype.ext ((cancel_epi _).mp (h₁.symm.trans h₁'))
  · obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := hu (restrictMap p a _) s.1 (map_restrictMap p a _)
      (by rw [s.2, map_restrictMap, Category.assoc])
    have hv : (eqToHom (restrict_obj p a (testMap _ Y)).symm ≫ p.map χ) ≫ p.map φ = testMap _ Y := by
      rw [Category.assoc, ← Functor.map_comp, h₁, map_restrictMap]
      simp
    refine ⟨⟨_, hv⟩, Subtype.ext ?_⟩
    rw [pairSection_eq hc χ (by simp) h₁, h₂]

set_option linter.overlappingInstances false in
/-- The maps of restrictions form a Zariski sheaf. -/
theorem isSheaf_isomPresheaf [p.IsStackInGroupoids (Scheme.etaleTopology.over B)]
    (a b : 𝒳) (h : p.obj a = p.obj b) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over (p.obj a).left) (isomPresheaf p a b h) := by
  intro Y S hS x hx
  let c' := testObj (p := p) a Y
  let ι : p.obj c' ⟶ testBase (p.obj a) Y := eqToHom (restrict_obj p a _)
  let S' : Sieve (p.obj c').left := (Sieve.overEquiv Y S).pullback ι.left
  let R : Sieve (p.obj c') := (Sieve.overEquiv (p.obj c')).symm S'
  have hR : R ∈ (Scheme.etaleTopology.over B) (p.obj c') :=
    GrothendieckTopology.overEquiv_symm_mem_over _ _ _
      (Scheme.etaleTopology.pullback_stable _ (Scheme.zariskiTopology_le_etaleTopology _ hS))
  -- the members of the sieve as schemes over `(p.obj a)`
  let Z {d : 𝒳} (m : d ⟶ c') : Over (p.obj a).left := Over.mk ((p.map m).left ≫ ι.left ≫ Y.hom)
  let f {d : 𝒳} (m : d ⟶ c') : Z m ⟶ Y := Over.homMk ((p.map m).left ≫ ι.left) (Category.assoc _ _ _)
  have hf {d : 𝒳} (m : d ⟶ c') (hm : R (p.map m)) : S (f m) := by
    have h := S.downward_closed ((Sieve.overEquiv_iff S _).mp hm)
      (Over.homMk (U := Z m) (𝟙 _) (by simp [Z]))
    convert h using 1
    exact Over.OverMorphism.ext (Category.id_comp _).symm
  let i {d : 𝒳} (m : d ⟶ c') : p.obj d ⟶ testBase (p.obj a) (Z m) := Over.homMk (𝟙 _) <| by
    change 𝟙 _ ≫ ((p.map m).left ≫ ι.left ≫ Y.hom) ≫ (p.obj a).hom = _
    rw [Category.id_comp, Category.assoc, Category.assoc, ← Over.w (p.map m), ← Over.w ι]
    rfl
  have hi {d : 𝒳} (m : d ⟶ c') : i m ≫ testMap (p.obj a) (Z m) = p.map (m ≫ restrictMap p a _) := by
    rw [Functor.map_comp, map_restrictMap]
    exact Over.OverMorphism.ext (Category.id_comp _)
  let ν {d : 𝒳} (m : d ⟶ c') : d ⟶ testObj (p := p) a (Z m) :=
    toRestrict (m ≫ restrictMap p a _) (i m) (hi m)
  have hν {d : 𝒳} (m : d ⟶ c') : ν m ≫ testObjMap a (f m) = m := by
    refine restrict_hom_ext ?_ (by simp [ν])
    rw [Functor.map_comp, map_toRestrict, map_testObjMap]
    have : i m ≫ testHom (p.obj a) (f m) = p.map m ≫ ι :=
      Over.OverMorphism.ext (Category.id_comp _)
    simp [reassoc_of% this, ι]
  let g : p.obj c' ⟶ p.obj b := ι ≫ testMap (p.obj a) Y ≫ eqToHom h
  let u : ∀ ⦃d : 𝒳⦄ (m : d ⟶ c'), R (p.map m) → (d ⟶ b) := fun d m hm ↦
    ν m ≫ (x (f m) (hf m hm)).1
  have hu ⦃d : 𝒳⦄ (m : d ⟶ c') (hm : R (p.map m)) : p.map (u m hm) = p.map m ≫ g := by
    have : i m ≫ testMap (p.obj a) (Z m) = p.map m ≫ ι ≫ testMap (p.obj a) Y :=
      Over.OverMorphism.ext (Category.id_comp _)
    rw [Functor.map_comp, map_toRestrict, (x (f m) (hf m hm)).2]
    simp [g, reassoc_of% this]
  have hx' {Z₁ Z₂ : Over (p.obj a).left} (f₁ : Z₁ ⟶ Y) (h₁ : S f₁) (f₂ : Z₂ ⟶ Y) (h₂ : S f₂) (e : Z₂ ⟶ Z₁)
      (he : e ≫ f₁ = f₂) : (x f₂ h₂).1 = testObjMap a e ≫ (x f₁ h₁).1 := by
    have := hx e (𝟙 Z₂) h₁ h₂ (by rw [he, Category.id_comp])
    rw [op_id, Functor.map_id_apply] at this
    rw [← this, isomPresheaf_map]
    rfl
  have hcomp ⦃d' d : 𝒳⦄ (n : d' ⟶ d) (m : d ⟶ c') (hm : R (p.map m))
      (hnm : R (p.map (n ≫ m))) : u (n ≫ m) hnm = n ≫ u m hm := by
    let e : Z (n ≫ m) ⟶ Z m := Over.homMk (p.map n).left <| by
      change (p.map n).left ≫ (p.map m).left ≫ ι.left ≫ Y.hom = (p.map (n ≫ m)).left ≫ _
      rw [Functor.map_comp, Over.comp_left, Category.assoc]
    have he : e ≫ f m = f (n ≫ m) := Over.OverMorphism.ext <| by
      change (p.map n).left ≫ (p.map m).left ≫ ι.left = (p.map (n ≫ m)).left ≫ ι.left
      rw [Functor.map_comp, Over.comp_left, Category.assoc]
    have key : ν (n ≫ m) ≫ testObjMap a e = n ≫ ν m := by
      refine restrict_hom_ext ?_ (by simp [ν])
      rw [Functor.map_comp, Functor.map_comp, map_toRestrict, map_toRestrict, map_testObjMap]
      have : i (n ≫ m) ≫ testHom (p.obj a) e = p.map n ≫ i m :=
        Over.OverMorphism.ext (by simp [i, e, testHom])
      simp [reassoc_of% this]
    change ν (n ≫ m) ≫ (x (f (n ≫ m)) (hf _ hnm)).1 = n ≫ ν m ≫ (x (f m) (hf m hm)).1
    rw [hx' (f m) (hf m hm) _ (hf _ hnm) e he, reassoc_of% key]
  obtain ⟨Φ, ⟨hΦ, hΦm⟩, huniq⟩ :=
    IsStackInGroupoids.existsUnique_hom_over g R hR u hu hcomp
  refine ⟨⟨Φ, hΦ⟩, fun W k hk ↦ ?_, fun s hs ↦ ?_⟩
  · let m : testObj (p := p) a W ⟶ c' := testObjMap a k
    have hm : R (p.map m) := by
      change (Sieve.overEquiv Y S) ((p.map m).left ≫ ι.left)
      have : p.map m ≫ ι = eqToHom (restrict_obj p a _) ≫ testHom (p.obj a) k := by
        simp [m, ι, map_testObjMap]
      rw [← Over.comp_left, this, Over.comp_left]
      refine (Sieve.overEquiv Y S).downward_closed ?_ _
      refine (Sieve.overEquiv_iff S k.left).mpr ?_
      have h := S.downward_closed hk
        (Over.homMk (U := Over.mk (k.left ≫ Y.hom)) (V := W) (𝟙 _) (by simp))
      convert h using 1
      exact Over.OverMorphism.ext (Category.id_comp _).symm
    refine Subtype.ext ((hΦm m hm).trans ?_)
    have he' : (p.map m).left ≫ ι.left = (eqToHom (restrict_obj p a _)).left ≫ k.left := by
      have : p.map m ≫ ι = eqToHom (restrict_obj p a _) ≫ testHom (p.obj a) k := by
        simp [m, ι, map_testObjMap]
      exact congrArg (fun t ↦ t.left) this
    let e : Z m ⟶ W := Over.homMk (eqToHom (restrict_obj p a (testMap (p.obj a) W))).left <| by
      change _ = (p.map m).left ≫ ι.left ≫ Y.hom
      rw [reassoc_of% he', ← Over.w k]
    change ν m ≫ (x (f m) _).1 = (x k hk).1
    rw [hx' k hk (f m) (hf m hm) e (Over.OverMorphism.ext he'.symm), ← Category.assoc]
    refine (congrArg (· ≫ (x k hk).1) (restrict_hom_ext (χ' := 𝟙 _) ?_ ?_)).trans
      (Category.id_comp _)
    · rw [Functor.map_comp, map_toRestrict, map_testObjMap]
      have : i m ≫ testHom (p.obj a) e = eqToHom (restrict_obj p a (testMap (p.obj a) W)) :=
        Over.OverMorphism.ext (Category.id_comp _)
      simp [reassoc_of% this]
    · simp [ν, m]
  · refine Subtype.ext (huniq s.1 ⟨s.2, fun d m hm ↦ ?_⟩)
    change m ≫ s.1 = ν m ≫ (x (f m) (hf m hm)).1
    rw [← hs (f m) (hf m hm)]
    exact ((congrArg (· ≫ s.1) (hν m).symm).trans (Category.assoc _ _ _) : m ≫ s.1 = ν m ≫ _)

end CategoryTheory.Functor.StackCriterion
