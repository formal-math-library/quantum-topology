import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Points
import Canon.Lemmas.AlgebraicGeometry.QuotientStack.TorsorSections
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.ClassifyingStack
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints

/-!
# Trivial torsors with an equivariant map

Let a smooth group scheme `G` act on `X`. A point `x` of `X` gives an equivariant map from the
trivial torsor to `X`, which sends `g` to `g⁻¹ x`. The maps between these torsors over `X` are the
points of `G` that take one point of `X` to the other. Every torsor with an equivariant map to `X`
is of this form over an étale covering.

## Main definitions and results

* `ClassicalLanglands.Bun.ofActionPoint`: the functor from the points of `X` to torsors with an
  equivariant map to `X`. It is full and faithful.
* `ClassicalLanglands.Bun.exists_hom_total`: every object is étale-locally in its image.
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open scoped MonObj

namespace ClassicalLanglands

variable {B : Scheme.{u}} {G X : Over B} {T T' T'' : Over B}

namespace ClassifyingStack

/-- The point of a trivial torsor that a point of the base and a point of the group give. -/
def trivialPoint (f : T ⟶ T') (g : T ⟶ G) : T ⟶ (𝟙_ (Over B) ⊗ T') ⊗ G :=
  lift (lift (toUnit T) f) g

theorem trivialPoint_comp_base (f : T ⟶ T') (g : T ⟶ G) :
    trivialPoint f g ≫ fst _ G ≫ snd _ _ = f :=
  (lift_fst_assoc _ _ _).trans (lift_snd _ _)

variable [GrpObj G]

theorem lift_one_comp {P : Over B} (q : (𝟙_ (Over B) ⊗ T) ⊗ G ⟶ P) :
    lift (𝟙 _) 1 ≫ q = snd _ T ≫ trivialPoint (𝟙 T) 1 ≫ q := by
  have h : snd (𝟙_ (Over B)) T ≫ lift (toUnit T) (𝟙 T) = 𝟙 _ :=
    hom_ext_unit (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  rw [trivialPoint, comp_lift_assoc, h, MonObj.comp_one]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom] {t : Bun (𝟙_ (Over B)) G}

/-- The map from the trivial torsor that a point of a torsor gives. -/
def ofPoint (r : T ⟶ t.torsor.tot) {f : T ⟶ t.base}
    (hf : r ≫ t.torsor.proj ≫ snd _ t.base = f) : trivialOn G T ⟶ t :=
  have h : (snd (𝟙_ (Over B)) T ≫ r) ≫ t.torsor.proj = 𝟙_ (Over B) ◁ f :=
    hom_ext_unit (by rw [whiskerLeft_snd, Category.assoc, Category.assoc, hf])
  ⟨f, t.torsor.ofPoint (snd _ T ≫ r) h⟩

theorem trivialPoint_ofPoint (f : T ⟶ T') (g : T ⟶ G) (r : T' ⟶ t.torsor.tot) {f' : T' ⟶ t.base}
    (hf : r ≫ t.torsor.proj ≫ snd _ t.base = f') :
    trivialPoint f g ≫ (ofPoint r hf).map.hom = lift (f ≫ r) g ≫ t.torsor.act := by
  change trivialPoint f g ≫ lift (fst (𝟙_ (Over B) ⊗ T') G ≫ snd _ T' ≫ r) (snd _ G) ≫
    t.torsor.act = _
  rw [trivialPoint, comp_lift_assoc, lift_snd, lift_fst_assoc, lift_snd_assoc]

theorem trivialPoint_comp_proj (m : trivialOn G T ⟶ t) :
    (trivialPoint (𝟙 T) 1 ≫ m.map.hom) ≫ t.torsor.proj ≫ snd _ t.base = m.base := by
  let f : T ⟶ t.base := m.base
  have h : m.map.hom ≫ t.torsor.proj ≫ snd _ t.base = (fst _ G ≫ snd _ T) ≫ f :=
    Bun.totalProj.naturality m
  have h' : trivialPoint (𝟙 T) (1 : T ⟶ G) ≫ (fst _ G ≫ snd _ T) ≫ f = f := by
    rw [trivialPoint, Category.assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp]
  exact (Category.assoc _ _ _).trans ((congrArg (trivialPoint (𝟙 T) 1 ≫ ·) h).trans h')

/-- Maps from a trivial torsor are determined at the unit section. -/
theorem trivialOn_hom_ext {m m' : trivialOn G T ⟶ t}
    (h : trivialPoint (𝟙 T) 1 ≫ m.map.hom = trivialPoint (𝟙 T) 1 ≫ m'.map.hom) : m = m' :=
  Bun.Hom.ext' ((trivialPoint_comp_proj m).symm.trans ((congrArg (· ≫ _) h).trans
    (trivialPoint_comp_proj m'))) (t.torsor.eq_of_unit_comp_eq ((lift_one_comp _).trans
      ((congrArg _ h).trans (lift_one_comp _).symm)))

end ClassifyingStack

namespace Bun

open ClassifyingStack

variable [GrpObj G] [ModObj G X]

theorem trivialPoint_comp (f : T ⟶ T') (g : T ⟶ G) (x : T' ⟶ X) :
    trivialPoint f g ≫ ((snd (𝟙_ (Over B) ⊗ T') G)⁻¹ • (fst _ G ≫ snd _ T' ≫ x)) =
      g⁻¹ • (f ≫ x) := by
  rw [trivialPoint, ModObj.comp_smul, GrpObj.comp_inv, lift_snd, lift_fst_assoc, lift_snd_assoc]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The map from a trivial torsor that a point of `X` gives is equivariant. -/
theorem isEquivariant_trivial (x : T ⟶ X) :
    (SchemeTorsor.trivial G T).IsEquivariant ((snd T G)⁻¹ • (fst T G ≫ x)) := by
  change lift (fst (T ⊗ G) G ≫ fst T G) ((fst (T ⊗ G) G ≫ snd T G) * snd (T ⊗ G) G) ≫
      ((snd T G)⁻¹ • (fst T G ≫ x)) =
    (snd (T ⊗ G) G)⁻¹ • (fst (T ⊗ G) G ≫ ((snd T G)⁻¹ • (fst T G ≫ x)))
  rw [ModObj.comp_smul, ModObj.comp_smul, GrpObj.comp_inv, GrpObj.comp_inv, lift_snd,
    lift_fst_assoc, smul_smul, mul_inv_rev, Category.assoc]

/-- The trivial torsor with the equivariant map that a point of `X` gives. -/
def trivialOver (x : T ⟶ X) : (equivariant (𝟙_ (Over B)) G X).FullSubcategory :=
  ⟨.mk (Y := trivialOn G T) ((snd (𝟙_ (Over B) ⊗ T) G)⁻¹ • (fst _ G ≫ snd _ T ≫ x)),
    isEquivariant_trivial (snd _ T ≫ x)⟩

variable {b : (equivariant (𝟙_ (Over B)) G X).FullSubcategory}

/-- The map over `X` from a trivial torsor that a point of a torsor gives. -/
def ofPoint (r : T ⟶ b.obj.left.torsor.tot) {f : T ⟶ b.obj.left.base}
    (hf : r ≫ b.obj.left.torsor.proj ≫ snd _ b.obj.left.base = f) {x : T ⟶ X}
    (hr : r ≫ b.obj.hom = x) : trivialOver (G := G) x ⟶ b :=
  ⟨CostructuredArrow.homMk (ClassifyingStack.ofPoint r hf) (by
    subst hr
    let P := b.obj.left.torsor
    let y : P.tot ⟶ X := b.obj.hom
    have h : P.act ≫ y = (snd P.tot G)⁻¹ • (fst P.tot G ≫ y) := b.property
    change (lift (fst (𝟙_ (Over B) ⊗ T) G ≫ snd _ T ≫ r) (snd _ G) ≫ P.act) ≫ y =
      (snd (𝟙_ (Over B) ⊗ T) G)⁻¹ • (fst _ G ≫ snd _ T ≫ r ≫ y)
    rw [Category.assoc, h, ModObj.comp_smul, GrpObj.comp_inv, lift_snd, lift_fst_assoc,
      Category.assoc, Category.assoc])⟩

theorem trivialOver_hom_ext {x : T ⟶ X} {m m' : trivialOver (G := G) x ⟶ b}
    (h : trivialPoint (𝟙 T) 1 ≫ m.hom.left.map.hom =
      trivialPoint (𝟙 T) 1 ≫ m'.hom.left.map.hom) : m = m' :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (trivialOn_hom_ext h))

/-- The map of trivial torsors over `X` that a point of the group gives. -/
def trivialMap {x : T ⟶ X} {x' : T' ⟶ X} (f : T ⟶ T') (g : T ⟶ G) (h : g • x = f ≫ x') :
    trivialOver (G := G) x ⟶ trivialOver x' :=
  ofPoint (b := trivialOver x') (trivialPoint f g) (trivialPoint_comp_base f g)
    ((trivialPoint_comp f g x').trans (by rw [← h, inv_smul_smul]))

theorem trivialPoint_trivialMap {x : T' ⟶ X} {x' : T'' ⟶ X} (f : T ⟶ T') (g : T ⟶ G)
    (f' : T' ⟶ T'') (g' : T' ⟶ G) (h : g' • x = f' ≫ x') :
    trivialPoint f g ≫ (trivialMap f' g' h).hom.left.map.hom =
      trivialPoint (f ≫ f') ((f ≫ g') * g) := by
  refine (trivialPoint_ofPoint (t := trivialOn G T'') f g (trivialPoint f' g')
    (trivialPoint_comp_base f' g')).trans ?_
  change lift (f ≫ trivialPoint f' g') g ≫
    lift (fst ((𝟙_ (Over B) ⊗ T'') ⊗ G) G ≫ fst _ G) ((fst _ G ≫ snd _ G) * snd _ G) = _
  rw [comp_lift, MonObj.comp_mul, lift_fst_assoc, lift_fst_assoc, lift_snd, trivialPoint,
    Category.assoc, lift_fst, Category.assoc, lift_snd, comp_lift, toUnit_unique (f ≫ toUnit T')]
  rfl

theorem trivialPoint_one_trivialMap {x : T ⟶ X} {x' : T' ⟶ X} (f : T ⟶ T') (g : T ⟶ G)
    (h : g • x = f ≫ x') :
    trivialPoint (𝟙 T) 1 ≫ (trivialMap f g h).hom.left.map.hom = trivialPoint f g := by
  rw [trivialPoint_trivialMap, mul_one, Category.id_comp, Category.id_comp]

open ActionPoint Pseudofunctor.CoGrothendieck

variable (G X) in
/-- The functor that sends a point of `X` to the trivial torsor with the equivariant map that it
gives. -/
def ofActionPoint :
    ∫ᶜ (actionPrestack.{w} G X) ⥤ (equivariant (𝟙_ (Over B)) G X).FullSubcategory where
  obj a := trivialOver a.fiber.point.down
  map f := trivialMap f.base f.fiber.1 f.fiber.2
  map_id a := trivialOver_hom_ext ((trivialPoint_one_trivialMap _ _ _).trans (by
    rw [id_val]
    exact (Category.comp_id _).symm))
  map_comp f g := trivialOver_hom_ext ((trivialPoint_one_trivialMap _ _ _).trans (by
    rw [comp_val]
    exact (trivialPoint_trivialMap _ _ _ _ g.fiber.2).symm.trans ((congrArg (· ≫ _)
      (trivialPoint_one_trivialMap _ _ f.fiber.2)).symm.trans (Category.assoc _ _ _))))

theorem ofActionPoint_comp_equivariantProj : ofActionPoint.{w} G X ⋙ equivariantProj _ G X =
    Pseudofunctor.CoGrothendieck.forget _ :=
  rfl

instance : (ofActionPoint.{w} G X).Faithful where
  map_injective {a b} f f' h := by
    have h' : trivialPoint f.base f.fiber.1 = trivialPoint f'.base f'.fiber.1 :=
      (trivialPoint_one_trivialMap _ _ f.fiber.2).symm.trans
        ((congrArg (fun m : trivialOver a.fiber.point.down ⟶ trivialOver b.fiber.point.down ↦
          trivialPoint (𝟙 a.base) 1 ≫ m.hom.left.map.hom) h).trans
            (trivialPoint_one_trivialMap _ _ f'.fiber.2))
    exact total_hom_ext ((trivialPoint_comp_base _ _).symm.trans
      ((congrArg (· ≫ fst _ G ≫ snd _ _) h').trans (trivialPoint_comp_base _ _)))
      ((lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ G) h').trans (lift_snd _ _)))

instance : (ofActionPoint.{w} G X).Full where
  map_surjective {a b} m := by
    let x : a.base ⟶ X := a.fiber.point.down
    let y : b.base ⟶ X := b.fiber.point.down
    let m' : (𝟙_ (Over B) ⊗ a.base) ⊗ G ⟶ (𝟙_ (Over B) ⊗ b.base) ⊗ G := m.hom.left.map.hom
    let r : a.base ⟶ (𝟙_ (Over B) ⊗ b.base) ⊗ G := trivialPoint (𝟙 _) 1 ≫ m'
    have hr : trivialPoint (r ≫ fst _ G ≫ snd _ _) (r ≫ snd _ G) = r :=
      CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans (hom_ext_unit
        ((lift_snd _ _).trans (Category.assoc _ _ _).symm))) (lift_snd _ _)
    have hm : m' ≫ ((snd _ G)⁻¹ • (fst _ G ≫ snd _ _ ≫ y)) =
        (snd _ G)⁻¹ • (fst _ G ≫ snd _ _ ≫ x) :=
      CostructuredArrow.w m.hom
    have h : (r ≫ snd _ G)⁻¹ • ((r ≫ fst _ G ≫ snd _ _) ≫ y) = x := by
      rw [← trivialPoint_comp, hr, Category.assoc, hm, trivialPoint_comp, inv_one, one_smul,
        Category.id_comp]
    have hg : (r ≫ snd _ G) • x = (r ≫ fst _ G ≫ snd _ _) ≫ y := by rw [← h, smul_inv_smul]
    exact ⟨⟨r ≫ fst _ G ≫ snd _ _, ⟨r ≫ snd _ G, hg⟩⟩,
      trivialOver_hom_ext ((trivialPoint_one_trivialMap _ _ hg).trans hr)⟩

/-- **Torsors with an equivariant map are étale-locally given by points of `X`.** -/
theorem exists_hom_total [Smooth G.hom] (b : (equivariant (𝟙_ (Over B)) G X).FullSubcategory) :
    ∃ R ∈ Scheme.etaleTopology.over B ((equivariantProj _ G X).obj b), ∀ ⦃T : Over B⦄ (f : T ⟶ _),
      R f → ∃ (x : T ⟶ X) (m : (ofActionPoint.{w} G X).obj (ActionPoint.total x) ⟶ b),
        (equivariantProj _ G X).map m = f := by
  obtain ⟨R, hR, h⟩ := exists_mem_etaleTopology_section b.obj.left
  refine ⟨R, hR, fun T f hf ↦ ?_⟩
  obtain ⟨s, hs⟩ := h f hf
  exact ⟨s ≫ b.obj.hom, ofPoint s hs rfl, rfl⟩

end Bun

end ClassicalLanglands
