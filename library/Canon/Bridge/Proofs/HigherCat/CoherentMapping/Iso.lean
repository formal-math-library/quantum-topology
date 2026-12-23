import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Reindex
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement

/-!
# Coherent transformations as maps into the cobar construction

A coherent family from `F` to `G` with parameters in `K` is the same as a natural family of maps
`F j ⊗ K ⟶ C j` into the cobar construction `C` of `G`: the prism of a string under `j` is the
map of the string, preceded by the image of the arrow to its first vertex. So the simplicial set
of homotopy coherent natural transformations is the simplicial set of maps into the cobar
construction, and this identification commutes with composition on either side.

## Main definitions and results

* `Canon.InjectiveReplacement.Family.homEquiv`: families as maps into the cobar construction.
* `HigherCat.Bridge.coherentNatIso F G : coherentNat F G ≅ mapSpace F (InjectiveReplacement.obj G)`.
* `HigherCat.Bridge.precomp_coherentNatIso`, `postcomp_coherentNatIso`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

namespace Canon.InjectiveReplacement

variable {J : Type} [SmallCategory J] {Y Z : J ⥤ SSet.{u}} {j j' : J} {C C' : SSet.{u}}

/-- A family of prisms with parameters in `C` is a map from `C` to the cobar construction. -/
def Family.homEquiv : Family Y j C ≃ (C ⟶ (obj Y).obj j) where
  toFun y :=
    { app := fun _ ↦ ↾fun x ↦ y.precomp (SSet.yonedaEquiv.symm x)
      naturality := fun l l' f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ Family.ext' fun m σ a ↦ ?_
        exact ((congrArg (· ▷ _ ≫ y.app σ a)
          (SSet.yonedaEquiv_symm_naturality_left f.unop x).symm).trans
            (by rw [comp_whiskerRight]; exact Category.assoc _ _ _)) }
  invFun c := ⟨fun _ σ a ↦ prism c σ a, fun _ _ σ a θ ↦ prism_restrict c σ a θ⟩
  left_inv y := by
    refine Family.ext' fun m σ a ↦ SSet.hom_ext fun l ↦ ?_
    ext ⟨x, t⟩
    exact congrArg (fun z ↦ (y.app σ a).app l (z, t)) ((C.map_id_apply _ x))
  right_inv c := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Family.ext' fun m σ a ↦
      SSet.hom_ext fun k ↦ ?_
    ext ⟨s, t⟩
    obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    refine (congrArg (fun y ↦ (Family.app y σ a).app k (_, t))
      (NatTrans.naturality_apply c f.op x)).trans ?_
    exact congrArg (fun s ↦ ((c.app l x).app σ a).app k (s, t))
      (SSet.stdSimplex.objEquiv.injective (Category.id_comp f))

/-- The map of a family is compatible with maps of parameters. -/
theorem Family.comp_homEquiv (h : C' ⟶ C) (y : Family Y j C) :
    h ≫ Family.homEquiv y = Family.homEquiv (y.precomp h) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Family.ext' fun m σ a ↦ ?_
  change SSet.yonedaEquiv.symm (h.app l x) ▷ _ ≫ y.app σ a =
    SSet.yonedaEquiv.symm x ▷ _ ≫ h ▷ _ ≫ y.app σ a
  rw [← SSet.yonedaEquiv_symm_comp, comp_whiskerRight, Category.assoc]

/-- Maps into the cobar construction are equal when their prisms are. -/
theorem hom_ext {c c' : C ⟶ (obj Y).obj j}
    (h : ∀ (m : ℕ) (σ : ComposableArrows J m) (a : j ⟶ σ.left), prism c σ a = prism c' σ a) :
    c = c' :=
  Family.homEquiv.symm.injective (Family.ext' h)

/-- The prisms of the map of a family are the prisms of the family. -/
theorem prism_homEquiv (y : Family Y j C) {m : ℕ} (σ : ComposableArrows J m) (a : j ⟶ σ.left) :
    prism (Family.homEquiv y) σ a = y.app σ a :=
  congrArg (fun z ↦ Family.app z σ a) (Family.homEquiv.symm_apply_apply y)

/-- The prisms of a composite with a map of parameters. -/
theorem prism_comp (h : C' ⟶ C) (c : C ⟶ (obj Y).obj j) {m : ℕ} (σ : ComposableArrows J m)
    (a : j ⟶ σ.left) : prism (h ≫ c) σ a = h ▷ _ ≫ prism c σ a :=
  rfl

/-- The prisms of a composite with an arrow of indices. -/
theorem prism_comp_map (c : C ⟶ (obj Y).obj j) (b : j ⟶ j') {m : ℕ} (σ : ComposableArrows J m)
    (a : j' ⟶ σ.left) : prism (c ≫ (obj Y).map b) σ a = prism c σ (b ≫ a) :=
  rfl

end Canon.InjectiveReplacement

namespace HigherCat.Bridge

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{u}} {K K' : SSet.{u}}

/-- A product of three simplicial sets with the last two factors exchanged. -/
def exchange (C A K : SSet.{u}) : (C ⊗ K) ⊗ A ≅ C ⊗ (A ⊗ K) where
  hom := lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _))
  inv := lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)
  hom_inv_id := by ext1 <;> simp
  inv_hom_id := by ext1 <;> simp

/-- The exchange is natural in the first factor. -/
theorem whiskerRight_exchange {C C' : SSet.{u}} (h : C ⟶ C') (A K : SSet.{u}) :
    (h ▷ K) ▷ A ≫ (exchange C' A K).hom = (exchange C A K).hom ≫ h ▷ (A ⊗ K) :=
  rfl

/-- The exchange is natural in the simplex. -/
theorem whiskerLeft_exchange (C : SSet.{u}) {A A' : SSet.{u}} (θ : A ⟶ A') (K : SSet.{u}) :
    (C ⊗ K) ◁ θ ≫ (exchange C A' K).hom = (exchange C A K).hom ≫ C ◁ (θ ▷ K) :=
  rfl

/-- The exchange is natural in the parameters. -/
theorem whiskerMiddle_exchange (C A : SSet.{u}) {K K' : SSet.{u}} (κ : K' ⟶ K) :
    (C ◁ κ) ▷ A ≫ (exchange C A K).hom = (exchange C A K').hom ≫ C ◁ (A ◁ κ) :=
  rfl

/-- The prisms under `j` of a coherent family. -/
def prismFamily {φ : CoherentFamily F G K} (h : φ.IsCoherent) (j : D) :
    Canon.InjectiveReplacement.Family G j (F.obj j ⊗ K) :=
  ⟨fun m σ a ↦ (exchange _ _ _).hom ≫ F.map a ▷ _ ≫ φ m σ, fun m N σ a θ ↦ by
    dsimp only
    rw [← Category.assoc, whiskerLeft_exchange, Category.assoc, whisker_exchange_assoc,
      ← h m N θ σ, F.map_comp, comp_whiskerRight, Category.assoc]
    rfl⟩

/-- The prism of a natural family at a string is determined by its value at the first vertex of
the string. -/
theorem prism_app_eq (ψ : F ⋙ tensorRight K ⟶ Canon.InjectiveReplacement.obj G) {j : D} {m : ℕ}
    (σ : ComposableArrows D m) (a : j ⟶ σ.left) :
    Canon.InjectiveReplacement.prism (ψ.app j) σ a =
      (F.map a ▷ K) ▷ _ ≫ Canon.InjectiveReplacement.prism (ψ.app σ.left) σ (𝟙 _) := by
  refine Eq.trans ?_ (Canon.InjectiveReplacement.prism_comp _ _ _ _)
  refine Eq.trans ?_ (congrArg (fun c ↦ Canon.InjectiveReplacement.prism c σ (𝟙 σ.left))
    (ψ.naturality a).symm)
  refine Eq.trans ?_ (Canon.InjectiveReplacement.prism_comp_map _ _ _ _).symm
  rw [Category.comp_id]

/-- The coherent family whose map at a string is the prism at the identity of its first vertex. -/
def ofNaturalFamily (ψ : F ⋙ tensorRight K ⟶ Canon.InjectiveReplacement.obj G) :
    CoherentFamily F G K :=
  fun _ σ ↦ (exchange _ _ _).inv ≫ Canon.InjectiveReplacement.prism (ψ.app σ.left) σ (𝟙 _)

/-- The family of a natural family of maps is coherent. -/
theorem ofNaturalFamily_isCoherent (ψ : F ⋙ tensorRight K ⟶ Canon.InjectiveReplacement.obj G) :
    (ofNaturalFamily ψ).IsCoherent := fun k n θ σ ↦ by
  refine (cancel_epi (exchange (F.obj σ.left) Δ[k] K).hom).1 ?_
  refine Eq.trans ?_ ((Canon.InjectiveReplacement.prism_restrict (ψ.app σ.left) σ (𝟙 _)
    θ).symm.trans ?_)
  · rw [Category.id_comp, prism_app_eq ψ (Canon.InjectiveReplacement.restrict σ θ)]
    change (exchange _ _ _).hom ≫ F.map (Canon.InjectiveReplacement.firstMap σ θ) ▷ _ ≫
        ((exchange _ _ _).inv ≫ Canon.InjectiveReplacement.prism
          (ψ.app (Canon.InjectiveReplacement.restrict σ θ).left)
          (Canon.InjectiveReplacement.restrict σ θ) (𝟙 _)) ≫
        G.map (Canon.InjectiveReplacement.lastMap σ θ) = _
    rw [← Category.assoc (exchange _ _ _).hom, ← whiskerRight_exchange, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
  · simp only [ofNaturalFamily, ← Category.assoc]
    refine congrArg (· ≫ Canon.InjectiveReplacement.prism _ _ _) ?_
    rw [← whiskerLeft_exchange, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl

/-- Coherent families as natural families of maps into the cobar construction. -/
def coherentEquiv (F G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    {φ : CoherentFamily F G K // φ.IsCoherent} ≃
      (F ⋙ tensorRight K ⟶ Canon.InjectiveReplacement.obj G) where
  toFun φ :=
    { app := fun j ↦ Canon.InjectiveReplacement.Family.homEquiv (prismFamily φ.2 j)
      naturality := fun j j' b ↦ by
        refine Canon.InjectiveReplacement.hom_ext fun m σ a ↦ ?_
        erw [Canon.InjectiveReplacement.prism_comp, Canon.InjectiveReplacement.prism_comp_map,
          Canon.InjectiveReplacement.prism_homEquiv, Canon.InjectiveReplacement.prism_homEquiv]
        change (F.map b ▷ K) ▷ _ ≫ (exchange _ _ _).hom ≫ F.map a ▷ _ ≫ φ.1 m σ =
          (exchange _ _ _).hom ≫ F.map (b ≫ a) ▷ _ ≫ φ.1 m σ
        rw [← Category.assoc, whiskerRight_exchange, F.map_comp, comp_whiskerRight,
          Category.assoc, Category.assoc] }
  invFun ψ := ⟨ofNaturalFamily ψ, ofNaturalFamily_isCoherent ψ⟩
  left_inv φ := by
    refine Subtype.ext (funext fun n ↦ funext fun σ ↦ ?_)
    change (exchange _ _ _).inv ≫
      Canon.InjectiveReplacement.prism (Canon.InjectiveReplacement.Family.homEquiv _) σ (𝟙 _) = _
    rw [Canon.InjectiveReplacement.prism_homEquiv]
    change (exchange _ _ _).inv ≫ (exchange _ _ _).hom ≫ F.map (𝟙 σ.left) ▷ _ ≫ φ.1 n σ = _
    rw [Iso.inv_hom_id_assoc, F.map_id, id_whiskerRight, Category.id_comp]
  right_inv ψ := by
    refine NatTrans.ext (funext fun j ↦ Canon.InjectiveReplacement.hom_ext fun m σ a ↦ ?_)
    rw [Canon.InjectiveReplacement.prism_homEquiv, prism_app_eq ψ σ a]
    change (exchange _ _ _).hom ≫ F.map a ▷ _ ≫ (exchange _ _ _).inv ≫ _ = _
    rw [← Category.assoc, ← whiskerRight_exchange, Category.assoc, Iso.hom_inv_id_assoc]

/-- The identification commutes with reparametrisation. -/
theorem coherentEquiv_comap (κ : K' ⟶ K) (φ : {φ : CoherentFamily F G K // φ.IsCoherent}) :
    Functor.whiskerLeft F ((tensoringRight SSet.{u}).map κ) ≫ coherentEquiv F G K φ =
      coherentEquiv F G K' ⟨φ.1.comap κ, φ.2.comap κ⟩ := by
  refine NatTrans.ext (funext fun j ↦ ?_)
  refine (Canon.InjectiveReplacement.Family.comp_homEquiv _ _).trans
    (congrArg Canon.InjectiveReplacement.Family.homEquiv
      (Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ ?_))
  change (F.obj j ◁ κ) ▷ _ ≫ (exchange _ _ _).hom ≫ F.map a ▷ _ ≫ φ.1 m σ =
    (exchange _ _ _).hom ≫ F.map a ▷ _ ≫ F.obj σ.left ◁ (Δ[m] ◁ κ) ≫ φ.1 m σ
  rw [← Category.assoc, whiskerMiddle_exchange, Category.assoc, whisker_exchange_assoc]

/-- Homotopy coherent natural transformations are the maps into the cobar construction. -/
def coherentNatIso (F G : D ⥤ SSet.{u}) :
    coherentNat F G ≅ Canon.mapSpace F (Canon.InjectiveReplacement.obj G) :=
  NatIso.ofComponents (fun l ↦ (coherentEquiv F G (SSet.stdSimplex.obj l.unop)).toIso)
    fun f ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      (coherentEquiv_comap (SSet.stdSimplex.map f.unop) φ).symm

/-- The identification commutes with composition in the source. -/
theorem precomp_coherentNatIso (α : F' ⟶ F) (G : D ⥤ SSet.{u}) :
    coherentNat.precomp α G ≫ (coherentNatIso F' G).hom =
      (coherentNatIso F G).hom ≫ Canon.mapSpace.precomp α (Canon.InjectiveReplacement.obj G) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    NatTrans.ext (funext fun j ↦ ?_)
  refine Eq.trans (congrArg Canon.InjectiveReplacement.Family.homEquiv
    (Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ ?_))
      (Canon.InjectiveReplacement.Family.comp_homEquiv (α.app j ▷ _) _).symm
  change (exchange _ _ _).hom ≫ F'.map a ▷ _ ≫ α.app σ.left ▷ _ ≫ φ.1 m σ =
    (α.app j ▷ SSet.stdSimplex.obj l.unop) ▷ _ ≫ (exchange _ _ _).hom ≫ F.map a ▷ _ ≫ φ.1 m σ
  rw [← comp_whiskerRight_assoc, α.naturality, comp_whiskerRight_assoc, ← Category.assoc,
    ← whiskerRight_exchange, Category.assoc]

/-- The identification commutes with composition in the target. -/
theorem postcomp_coherentNatIso (F : D ⥤ SSet.{u}) (β : G ⟶ G') :
    coherentNat.postcomp F β ≫ (coherentNatIso F G').hom =
      (coherentNatIso F G).hom ≫ Canon.mapSpace.postcomp F (Canon.InjectiveReplacement.map β) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    NatTrans.ext (funext fun j ↦ SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ ?_)
  change SSet.yonedaEquiv.symm z ▷ _ ≫ (exchange _ _ _).hom ≫ F.map a ▷ _ ≫ φ.1 m σ ≫
      β.app σ.right =
    (SSet.yonedaEquiv.symm z ▷ _ ≫ (exchange _ _ _).hom ≫ F.map a ▷ _ ≫ φ.1 m σ) ≫ β.app σ.right
  simp only [Category.assoc]

end HigherCat.Bridge
