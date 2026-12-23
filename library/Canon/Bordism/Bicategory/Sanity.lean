/-
Tests of strict homomorphisms to the oriented bordism bicategory.
-/
import Canon.Bordism.Bicategory
import Canon.Bordism.Category
import Canon.Bordism.Circle
import Canon.Lemmas.Bicategory.ChaoticStructureCells
import Canon.Lemmas.Bicategory.DeloopFourSymmetric
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.StrictHomomorphismMaps
import Canon.Lemmas.Bicategory.ThinSymmetricBundle
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.ProductCollar
import Canon.Lemmas.Supplements.SymmetricBicategory.MiddleUnitor
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Tests of strict homomorphisms to the oriented bordism bicategory

* Products: the cylinder is the bordism of the identity and of no other map; the bordism of a
  diffeomorphism is a product in one way only, and represents the morphism of the diffeomorphism in
  the bordism category.
* Strict homomorphisms of bicategories (`bicategoryCells_iff`): they are the maps that preserve all
  operations of a bicategory on the nose.  Forgetting a structure on the objects is one.  Between
  one-object bicategories they are the homomorphisms of monoids, on the 1-cells
  (`bicategoryCells_chaotic_iff`) or on the 2-cells (`bicategoryCells_deloop_iff`).
* Strict symmetric monoidal homomorphisms: the identity is one between two structures on one
  bicategory exactly when the structures are equal (`monoidalCells_refl_iff`), so that no part of
  the structure is left out.  Models show each part at work: the unit object and the tensor product
  of objects (`monoidalCells_thin_iff`), the structure 1-cells (`monoidalCells_letters_iff`) and the
  structure 2-cells (`monoidalCells_deloop_iff`).  The maps of a homomorphism that is strict in the
  sense of `SymmetricMonoidalHomomorphism.IsStrict` are a strict homomorphism of bicategories
  (`bicategoryCells_of_isStrict`) and carry the structure 1-cells to structure 1-cells
  (`map_associator_of_isStrict`, `map_unitors_of_isStrict`, `map_braiding_of_isStrict`).
* Bordism bicategories: the bordism of a composite is a gluing of the two bordisms, and the bordism
  of a tensor product is their disjoint union.
-/

namespace BordismB.BicategorySanity

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

section Bordisms

open scoped Manifold ContDiff

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-! ### Products -/

/-- The cylinder over `M` is the product `[0, 1] × M`, with the outgoing end read through the
identity. -/
theorem isProduct_cylinder (M : ClosedOrientedManifold m) :
    IsProduct (cylinder M) id (cylinderDiffeomorph M).symm := by
  refine ⟨preserves_cylinderDiffeomorph_symm M, fun t x u hu => ?_, fun t x u hu => ?_⟩
  · have h : cylinderInCollar M.carrier (t, x) = (u, x) :=
      Prod.ext (Subtype.ext (by rw [cylinderInCollar_fst, hu]; rfl)) rfl
    exact congrArg (cylinderDiffeomorph M).symm h
  · have h : cylinderOutCollar M.carrier (t, x) = (u, x) :=
      Prod.ext (Subtype.ext (by rw [cylinderOutCollar_fst, hu]; rfl)) rfl
    exact congrArg (cylinderDiffeomorph M).symm h

/-- The bordism attached to an orientation-preserving diffeomorphism `f : M ≃ N` is the product
`[0, 1] × M`, with the outgoing end read through `f`. -/
theorem isProduct_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    IsProduct (ofDiffeo f hf) f (cylinderDiffeomorph M).symm := by
  refine ⟨preserves_cylinderDiffeomorph_symm M, fun t x u hu => ?_, fun t x u hu => ?_⟩
  · have h : cylinderInCollar M.carrier (t, x) = (u, x) :=
      Prod.ext (Subtype.ext (by rw [cylinderInCollar_fst, hu]; rfl)) rfl
    exact congrArg (cylinderDiffeomorph M).symm h
  · have h : cylinderOutCollar M.carrier (t, f.symm (f x)) = (u, x) :=
      Prod.ext (Subtype.ext (by rw [cylinderOutCollar_fst, hu]; rfl)) (f.symm_apply_apply x)
    exact congrArg (cylinderDiffeomorph M).symm h

section Chart

variable {S : BordismB M N} {f f' : M.carrier → N.carrier}
  {c c' : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}

/-- In a product, the two collars are the collars of the cylinder, read in the chart. -/
theorem isProduct_collars (h : IsProduct S f c) :
    (∀ p, S.inCollar p = c (cylinderInCollar M.carrier p)) ∧
      ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x)) :=
  ⟨fun p => h.2.1 p.1 p.2 (cylinderInCollar M.carrier p).1 (cylinderInCollar_fst p),
    fun t x => h.2.2 t x (cylinderOutCollar M.carrier (t, x)).1 (cylinderOutCollar_fst (t, x))⟩

/-- A bordism has at most one product chart, and the chart determines the map through which
the outgoing end is read. -/
theorem isProduct_unique (h : IsProduct S f c) (h' : IsProduct S f' c') : f = f' ∧ c = c' :=
  productChart_unique (isProduct_collars h).1 (isProduct_collars h).2 (isProduct_collars h').1
    (isProduct_collars h').2

/-- In a product, the map through which the outgoing end is read is a bijection from the points
of the source to the points of the target. -/
theorem isProduct_bijective (h : IsProduct S f c) : Function.Bijective f :=
  productChart_bijective (isProduct_collars h).1 (isProduct_collars h).2

/-- In a product, the map through which the outgoing end is read is a diffeomorphism from the
source to the target. -/
theorem isProduct_diffeomorph (h : IsProduct S f c) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier, ⇑φ = f :=
  productChart_exists_diffeomorph (isProduct_collars h).1 (isProduct_collars h).2

/-- In a product, the chart sends `{0} × M` to the incoming boundary and `{1} × M` to the
outgoing boundary, read through `f`. -/
theorem isProduct_apply_zero_one (h : IsProduct S f c) (x : M.carrier) :
    c (⟨0, le_rfl, zero_le_one⟩, x) = S.inCollar (Manifold.halfLineMk 0, x) ∧
      c (⟨1, zero_le_one, le_rfl⟩, x) = S.outCollar (Manifold.halfLineMk 0, f x) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0
    simp
  exact ⟨(h.2.1 _ x ⟨0, le_rfl, zero_le_one⟩ (by rw [h0]; norm_num)).symm,
    (h.2.2 _ x ⟨1, zero_le_one, le_rfl⟩ (by rw [h0]; norm_num)).symm⟩

end Chart

/-- A product read through the identity represents the identity of the oriented bordism
category. -/
theorem mk_eq_id_of_isProduct {S : BordismB M M}
    {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h : IsProduct S id c) : (Hom.mk S : M ⟶ M) = 𝟙 M :=
  Hom.mk_eq_mk (productChart_equiv_cylinder (isProduct_collars h).1 (isProduct_collars h).2)

/-- The bordism of an orientation-preserving diffeomorphism `f` represents the morphism attached
to `f` in the oriented bordism category. -/
theorem mk_eq_mk_ofDiffeo_of_isProduct {S : BordismB M N}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h : IsProduct S f c) : (Hom.mk S : M ⟶ N) = Hom.mk (ofDiffeo f hf) := by
  obtain ⟨d, h'⟩ : ∃ d, IsProduct (ofDiffeo f hf) f d := ⟨_, isProduct_ofDiffeo f hf⟩
  refine Hom.mk_eq_mk (Equiv.of_forall (c.symm.trans d)
    (h.1.diffeomorph_symm.diffeomorph_trans h'.1) (fun p => ?_) fun p => ?_)
  · rw [(isProduct_collars h).1, (isProduct_collars h').1]
    exact congrArg d (c.symm_apply_apply _)
  · obtain ⟨x, hx⟩ := (isProduct_bijective h).2 p.2
    rw [← Prod.mk.eta (p := p), ← hx, (isProduct_collars h).2, (isProduct_collars h').2]
    exact congrArg d (c.symm_apply_apply _)

/-- The bordism `S` is the bordism of the map `f`, through some chart. -/
def IsBordismOf (S : BordismB M N) (f : M.carrier → N.carrier) : Prop :=
  ∃ c, IsProduct S f c

/-- The bordisms of `f` and of `g`, glued, are the bordism of `g ∘ f`. -/
theorem mk_comp_mk_of_isProduct {P : ClosedOrientedManifold m} {S : BordismB M N}
    {T : BordismB N P} {U : BordismB M P}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : N.orientation.Preserves P.orientation g)
    (hS : IsBordismOf S f) (hT : IsBordismOf T g) (hU : IsBordismOf U (g ∘ f)) :
    (Hom.mk S ≫ Hom.mk T : M ⟶ P) = Hom.mk U := by
  obtain ⟨⟨_, hS⟩, ⟨_, hT⟩, ⟨_, hU⟩⟩ := And.intro hS (And.intro hT hU)
  have hfg : M.orientation.Preserves P.orientation (f.trans g) := hf.diffeomorph_trans hg
  rw [mk_eq_mk_ofDiffeo_of_isProduct f hf hS, mk_eq_mk_ofDiffeo_of_isProduct g hg hT,
    mk_eq_mk_ofDiffeo_of_isProduct (f.trans g) hfg hU]
  exact Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq f hf g hg hfg

/-- The cylinder over `M` is not the bordism of a map other than the identity. -/
theorem not_isProduct_cylinder_of_ne (M : ClosedOrientedManifold m) (g : M.carrier → M.carrier)
    (c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯
      (cylinder M).carrier) (hg : g ≠ id) : ¬ IsProduct (cylinder M) g c :=
  fun h => hg (isProduct_unique h (isProduct_cylinder M)).1

/-- A bordism from the empty manifold which has a point is not the bordism of a map. -/
theorem not_isProduct_of_nonempty (W : BordismB (ClosedOrientedManifold.empty m) N)
    [Nonempty W.carrier] (f : (ClosedOrientedManifold.empty m).carrier → N.carrier)
    (c : (Set.Icc (0 : ℝ) 1 × (ClosedOrientedManifold.empty m).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m),
      𝓡∂ (m + 1)⟯ W.carrier) : ¬ IsProduct W f c :=
  fun _ => isEmptyElim (c.symm (Classical.arbitrary W.carrier)).2

/-! ### Classes of mapping cylinders -/

/-- Two classes which are mapping cylinders of the same map are equal. -/
theorem isMappingCylinder_unique {S T : BordismB M N} {c c' : TwoBordism.Class S T}
    {ψ : S.carrier → T.carrier} (h : c.IsMappingCylinder ψ) (h' : c'.IsMappingCylinder ψ) :
    c = c' := by
  obtain ⟨Ψ, hΨ, hin, hout, hψ, rfl⟩ := h
  obtain ⟨Ψ', hΨ', hin', hout', hψ', rfl⟩ := h'
  obtain rfl : Ψ = Ψ' := Diffeomorph.ext fun p => (hψ p).trans (hψ' p).symm
  rfl

/-- A class which is a mapping cylinder is the class of a diffeomorphism of the two bordisms:
they are equivalent. -/
theorem equiv_of_isMappingCylinder {S T : BordismB M N} {c : TwoBordism.Class S T}
    {ψ : S.carrier → T.carrier} (h : c.IsMappingCylinder ψ) : S.Equiv T ∧ Function.Bijective ψ := by
  obtain ⟨Ψ, hΨ, hin, hout, hψ, -⟩ := h
  exact ⟨⟨Ψ, hΨ, hin, hout⟩, (funext hψ : ⇑Ψ = ψ) ▸ Ψ.bijective⟩

/-- A class between two products which is the mapping cylinder of a map `Θ`: the map carries the
incoming end `{0} × M` of the first product to that of the second, point by point. -/
theorem isMappingCylinder_apply_zero {S T : BordismB M N} {f g : M.carrier → N.carrier}
    {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    {c' : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ T.carrier}
    (hS : IsProduct S f c) (hT : IsProduct T g c') {κ : TwoBordism.Class S T}
    {Θ : S.carrier → T.carrier} (hκ : κ.IsMappingCylinder Θ) (x : M.carrier) :
    Θ (c (⟨0, le_rfl, zero_le_one⟩, x)) = c' (⟨0, le_rfl, zero_le_one⟩, x) := by
  obtain ⟨Ψ, -, ⟨δ, hδ, hin⟩, -, hΘ, -⟩ := hκ
  rw [(isProduct_apply_zero_one hS x).1, (isProduct_apply_zero_one hT x).1, ← hΘ]
  refine hin _ ?_
  show Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ
  simpa using hδ

end Bordisms

/-! ### Strict homomorphisms of bicategories -/

section Strict

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {E : Type u₃} [Bicategory.{w₃, v₃} E]

/-- A bicategory whose objects are objects of `D` with further structure, and whose 1-cells and
2-cells are those of `D`: forgetting the structure is a strict homomorphism. -/
theorem bicategoryCells_induced {B : Type*} (F : B → D) :
    BicategoryCells (.of D) (InducedBicategory D F) F InducedBicategory.Hom.hom
      InducedBicategory.Hom₂.hom :=
  ⟨InducedBicategory.forget, rfl⟩

/-- The three maps of `F` preserve the identities and the composites of 1-cells and of 2-cells. -/
structure PreservesComposites (F : PrelaxFunctorStruct C D) : Prop where
  map_id (a : C) : F.map (𝟙 a) = 𝟙 (F.obj a)
  map_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : F.map (f ≫ g) = F.map f ≫ F.map g
  map₂_id {a b : C} (f : a ⟶ b) : F.map₂ (𝟙 f) = 𝟙 (F.map f)
  map₂_comp {a b : C} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    F.map₂ (η ≫ θ) = F.map₂ η ≫ F.map₂ θ

/-- The three maps of `F` preserve the two whiskerings, the associators and the unitors. -/
structure PreservesWhiskers (F : PrelaxFunctorStruct C D) : Prop where
  map₂_whiskerLeft {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    HEq (F.map₂ (f ◁ η)) (F.map f ◁ F.map₂ η)
  map₂_whiskerRight {a b c : C} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    HEq (F.map₂ (η ▷ h)) (F.map₂ η ▷ F.map h)
  map₂_associator {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (F.map₂ (α_ f g h).hom) (α_ (F.map f) (F.map g) (F.map h)).hom
  map₂_leftUnitor {a b : C} (f : a ⟶ b) : HEq (F.map₂ (λ_ f).hom) (λ_ (F.map f)).hom
  map₂_rightUnitor {a b : C} (f : a ⟶ b) : HEq (F.map₂ (ρ_ f).hom) (ρ_ (F.map f)).hom

/-- Three maps are a strict homomorphism exactly when they preserve every operation of a
bicategory on the nose. -/
theorem bicategoryCells_iff (F : PrelaxFunctorStruct C D) :
    BicategoryCells (.of D) C F.obj F.map F.map₂ ↔ PreservesComposites F ∧ PreservesWhiskers F := by
  constructor
  · intro K
    obtain ⟨F, rfl⟩ : ∃ G : StrictPseudofunctor C D, G.toPrelaxFunctorStruct = F :=
      K.exists_strictPseudofunctor
    exact ⟨⟨F.map_id, F.map_comp, F.map₂_id, F.map₂_comp⟩, {
      map₂_whiskerLeft f _ _ η := by
        simp [F.map₂_whisker_left, F.mapComp_eq_eqToIso, eqToHom_comp_heq_iff]
      map₂_whiskerRight η h := by
        simp [F.map₂_whisker_right, F.mapComp_eq_eqToIso, eqToHom_comp_heq_iff]
      map₂_associator f g h := by
        simp [F.map₂_associator, F.mapComp_eq_eqToIso, eqToHom_comp_heq_iff]
      map₂_leftUnitor f := by
        simp [F.map₂_left_unitor, F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso]
      map₂_rightUnitor f := by
        simp [F.map₂_right_unitor, F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso] }⟩
  · rintro ⟨h, h'⟩
    let G : StrictPseudofunctor C D := .mk' {
      obj := F.obj
      map := F.map
      map₂ := F.map₂
      map_id := h.map_id
      map_comp := h.map_comp
      map₂_id := h.map₂_id
      map₂_comp := h.map₂_comp
      map₂_whisker_left f _ _ η :=
        (conj_eqToHom_iff_heq _ _ (h.map_comp _ _) (h.map_comp _ _)).2 (h'.map₂_whiskerLeft f η)
      map₂_whisker_right η f :=
        (conj_eqToHom_iff_heq _ _ (h.map_comp _ _) (h.map_comp _ _)).2 (h'.map₂_whiskerRight η f)
      map₂_left_unitor f := by
        simpa using (conj_eqToHom_iff_heq _ _ (by rw [h.map_comp, h.map_id]) rfl).2
          (h'.map₂_leftUnitor f)
      map₂_right_unitor f := by
        simpa using (conj_eqToHom_iff_heq _ _ (by rw [h.map_comp, h.map_id]) rfl).2
          (h'.map₂_rightUnitor f)
      map₂_associator f g k := (conj_eqToHom_iff_heq _ _ (by rw [h.map_comp, h.map_comp])
        (by rw [h.map_comp, h.map_comp])).2 (h'.map₂_associator f g k) }
    exact ⟨G, rfl⟩

/-- The composite of two strict homomorphisms is strict. -/
theorem bicategoryCells_comp {F : PrelaxFunctorStruct C D} {G : PrelaxFunctorStruct D E}
    (hF : BicategoryCells (.of D) C F.obj F.map F.map₂)
    (hG : BicategoryCells (.of E) D G.obj G.map G.map₂) :
    BicategoryCells (.of E) C (F.comp G).obj (F.comp G).map (F.comp G).map₂ := by
  obtain ⟨F, rfl⟩ : ∃ H : StrictPseudofunctor C D, H.toPrelaxFunctorStruct = F :=
    hF.exists_strictPseudofunctor
  obtain ⟨G, rfl⟩ : ∃ H : StrictPseudofunctor D E, H.toPrelaxFunctorStruct = G :=
    hG.exists_strictPseudofunctor
  exact ⟨F.comp G, rfl⟩

end Strict

section Models

open ChaoticSymmetric DeloopFour

/-- Maps of `ℤ/4`, as maps of the 2-cells of its double delooping, are strict homomorphisms exactly
when they are additive. -/
theorem bicategoryCells_deloop_iff (φ : ZMod 4 → ZMod 4) :
    BicategoryCells (.of Deloop) Deloop (fun a => a) (fun f => f)
      (fun {_ _ f g} η => (isoOf (x := f) (y := g) (φ (val η))).hom) ↔
      ∀ x y, φ (x + y) = φ x + φ y := by
  refine (bicategoryCells_iff { obj := _, map := _, map₂ := _ }).trans
    ⟨fun K x y => K.1.map₂_comp (a := pt) (b := pt) (f := ()) (g := ()) (h := ()) (isoOf x).hom
      (isoOf y).hom, fun h => ?_⟩
  have h0 : φ 0 = 0 := by simpa using h 0 0
  exact ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ => h0, fun η θ => h (val η) (val θ)⟩,
    fun _ _ _ _ => .rfl, fun _ _ => .rfl, fun _ _ _ => heq_of_eq h0, fun _ => heq_of_eq h0,
    fun _ => heq_of_eq h0⟩

/-- Maps of monoids, as maps of the 1-cells of the bicategories with one object and one 2-cell
between any two 1-cells, are strict homomorphisms exactly when they are multiplicative. -/
theorem bicategoryCells_chaotic_iff {M N : Type} [Monoid M] [Monoid N] (φ : M → N) :
    BicategoryCells (.of (MonoidalSingleObj (ChaoticMonoid N)))
      (MonoidalSingleObj (ChaoticMonoid M)) (fun _ => MonoidalSingleObj.star _)
      (fun f => cell (φ (elt f))) (fun _ => (twoCellIso _ _).hom) ↔
      φ 1 = 1 ∧ ∀ x y, φ (x * y) = φ x * φ y := by
  refine (bicategoryCells_iff { obj := _, map := _, map₂ := _ }).trans ⟨fun K => ?_, ?_⟩
  · let X := MonoidalSingleObj.star (ChaoticMonoid M)
    exact ⟨congrArg elt (K.1.map_id X), fun x y =>
      congrArg elt (K.1.map_comp (cell x : X ⟶ X) (cell y : X ⟶ X))⟩
  · rintro ⟨h1, h⟩
    exact ⟨⟨fun _ => congrArg ChaoticMonoid.mk h1, fun _ _ => congrArg ChaoticMonoid.mk (h _ _),
      fun _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => .rfl, fun _ _ => .rfl, fun _ _ _ => .rfl,
      fun _ => .rfl, fun _ => .rfl⟩

end Models

/-! ### Strict symmetric monoidal homomorphisms -/

/-- The identity maps of a symmetric monoidal bicategory are a strict symmetric monoidal
homomorphism. -/
theorem monoidalCells_id (M : SymMonBicat.{w₁, v₁, u₁}) :
    MonoidalCells M M (fun a => a) (fun f => f) (fun η => η) where
  exists_strictPseudofunctor := ⟨.id M.carrier, rfl⟩
  map_tensorObj _ _ := rfl
  map_tensorUnit := rfl
  map_tensorHom _ _ := .rfl
  map_tensorMap₂ _ _ := .rfl
  map_tensorIdIso _ _ := .rfl
  map_tensorMapComp _ _ _ _ := .rfl
  map_associator _ _ _ := ⟨.rfl, .rfl, .rfl, .rfl⟩
  map_assocNat _ _ _ := .rfl
  map_pentagonator _ _ _ _ := .rfl
  map_leftUnitor _ := ⟨.rfl, .rfl, .rfl, .rfl⟩
  map_leftUnitorNat _ := .rfl
  map_rightUnitor _ := ⟨.rfl, .rfl, .rfl, .rfl⟩
  map_rightUnitorNat _ := .rfl
  map_twoUnitors _ _ := ⟨.rfl, .rfl, .rfl⟩
  map_braiding _ _ := ⟨.rfl, .rfl, .rfl, .rfl⟩
  map_braidingNat _ _ := .rfl
  map_hexagonators _ _ _ := ⟨.rfl, .rfl⟩
  map_syllepsis _ _ := .rfl

section IsStrict

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
  {F : PrelaxFunctorStruct M.carrier N.carrier}

/-- `F` consists of the maps of a symmetric monoidal homomorphism that is strict, in that its
comparison cells are coherence cells. -/
def IsStrictHomomorphism (F : PrelaxFunctorStruct M.carrier N.carrier) : Prop :=
  ∃ H : SymmetricMonoidalHomomorphism M N, H.IsStrict ∧ H.toPrelaxFunctorStruct = F

/-- The maps of a strict symmetric monoidal homomorphism are a strict homomorphism of
bicategories. -/
theorem bicategoryCells_of_isStrict (h : IsStrictHomomorphism F) :
    BicategoryCells (.of N) M F.obj F.map F.map₂ := by
  obtain ⟨H, h, rfl⟩ := h
  exact ⟨{ toPseudofunctor := H.toPseudofunctor
           map_id a := (h.mapId_eq a).1
           mapId_eq_eqToIso a := (h.mapId_eq a).2
           map_comp f g := (h.mapComp_eq f g).1
           mapComp_eq_eqToIso f g := (h.mapComp_eq f g).2 }, rfl⟩

/-- The maps of a strict symmetric monoidal homomorphism carry the tensor product of 1-cells and
the associator to those of the target. -/
theorem map_associator_of_isStrict (h : IsStrictHomomorphism F) {a a' b b' : M} (f : a ⟶ a')
    (g : b ⟶ b') (c : M) :
    HEq (F.map (M.monoidal.tensorHom f g)) (N.monoidal.tensorHom (F.map f) (F.map g)) ∧
    HEq (F.map (M.monoidal.assocApp a b c))
      (N.monoidal.assocApp (F.obj a) (F.obj b) (F.obj c)) := by
  obtain ⟨H, h, rfl⟩ := h
  exact ⟨h.map_tensorHom f g, h.map_associator a b c⟩

/-- The maps of a strict symmetric monoidal homomorphism carry the unitors to those of the
target. -/
theorem map_unitors_of_isStrict (h : IsStrictHomomorphism F) (a : M) :
    HEq (F.map (M.monoidal.tensorUnit.lApp a)) (N.monoidal.tensorUnit.lApp (F.obj a)) ∧
    HEq (F.map (M.monoidal.tensorUnit.rApp a)) (N.monoidal.tensorUnit.rApp (F.obj a)) := by
  obtain ⟨H, h, rfl⟩ := h
  exact ⟨h.map_leftUnitor a, h.map_rightUnitor a⟩

/-- The maps of a strict symmetric monoidal homomorphism carry the braiding to that of the
target. -/
theorem map_braiding_of_isStrict (h : IsStrictHomomorphism F) (a b : M) :
    HEq (F.map (M.symmetric.braiding.bApp a b))
      (N.symmetric.braiding.bApp (F.obj a) (F.obj b)) := by
  obtain ⟨H, h, rfl⟩ := h
  exact h.map_braiding a b

end IsStrict

section Structures

open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Adjoint equivalences of homomorphisms of bicategories are equal when they have the same
components, the same naturality 2-cells of the first transformation and the same units and
counits. -/
theorem equivalence_ext {F G : B ⥤ᵖ C} {e e' : Bicategory.Equivalence F G}
    (h₁ : ∀ a, e.hom.app a = e'.hom.app a)
    (h₂ : ∀ {a b : B} (f : a ⟶ b), HEq (e.hom.naturality f).hom (e'.hom.naturality f).hom)
    (h₃ : ∀ a, e.inv.app a = e'.inv.app a)
    (h₄ : ∀ a, HEq (e.unit.hom.as.app a) (e'.unit.hom.as.app a))
    (h₅ : ∀ a, HEq (e.counit.hom.as.app a) (e'.counit.hom.as.app a)) : e = e' := by
  obtain ⟨θ, ι, unit, counit, _⟩ := e
  obtain ⟨θ', ι', unit', counit', _⟩ := e'
  obtain rfl : θ = θ' := by
    obtain ⟨app, nat, _, _, _⟩ := θ
    obtain ⟨app', nat', _, _, _⟩ := θ'
    obtain rfl : app = app' := funext h₁
    obtain rfl : @nat = @nat' := by
      funext a b f
      exact Iso.ext (eq_of_heq (h₂ f))
    rfl
  obtain rfl : ι = ι' := by
    obtain ⟨app, nat, _, _, _⟩ := ι
    obtain ⟨app', nat', _, _, _⟩ := ι'
    obtain rfl : app = app' := funext h₃
    have h : ∀ {a b : B} (f : a ⟶ b), nat f = nat' f := by
      intro a b f
      have h := unit.hom.as.naturality f
      have h' := unit'.hom.as.naturality f
      rw [← show unit.hom.as.app a = unit'.hom.as.app a from eq_of_heq (h₄ a)] at h'
      rw [← show unit.hom.as.app b = unit'.hom.as.app b from eq_of_heq (h₄ b)] at h'
      have hi : IsIso (unit.hom.as.app b) := ⟨unit.inv.as.app b,
        congrArg (fun m => m.as.app b) unit.hom_inv_id,
        congrArg (fun m => m.as.app b) unit.inv_hom_id⟩
      have e : (α_ (F.map f) (θ.app b) (app b)).inv ≫ (θ.naturality f).hom ▷ app b ≫
            (α_ (θ.app a) (G.map f) (app b)).hom ≫ θ.app a ◁ (nat f).hom ≫
              (α_ (θ.app a) (app a) (F.map f)).inv =
          (α_ (F.map f) (θ.app b) (app b)).inv ≫ (θ.naturality f).hom ▷ app b ≫
            (α_ (θ.app a) (G.map f) (app b)).hom ≫ θ.app a ◁ (nat' f).hom ≫
              (α_ (θ.app a) (app a) (F.map f)).inv :=
        (cancel_epi (F.map f ◁ unit.hom.as.app b)).1 (h.trans h'.symm)
      rw [cancel_epi, cancel_epi, cancel_epi, cancel_mono] at e
      let η : 𝟙 (F.obj a) ≅ θ.app a ≫ app a := ⟨unit.hom.as.app a, unit.inv.as.app a,
        congrArg (fun m => m.as.app a) unit.hom_inv_id,
        congrArg (fun m => m.as.app a) unit.inv_hom_id⟩
      let ε : app a ≫ θ.app a ≅ 𝟙 (G.obj a) := ⟨counit.hom.as.app a, counit.inv.as.app a,
        congrArg (fun m => m.as.app a) counit.hom_inv_id,
        congrArg (fun m => m.as.app a) counit.inv_hom_id⟩
      exact Iso.ext (((Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence
        _).functor.map_injective e)
    obtain rfl : @nat = @nat' := by
      funext a b f
      exact h f
    rfl
  obtain rfl : unit = unit' :=
    Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun a => eq_of_heq (h₄ a))
  obtain rfl : counit = counit' :=
    Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun a => eq_of_heq (h₅ a))
  rfl

/-- Two homomorphisms from the square of a bicategory are equal when they have the same values and
the same comparison 2-cells. -/
theorem tensor_ext {T T' : B × B ⥤ᵖ C} (h₁ : ∀ a b, T.obj (a, b) = T'.obj (a, b))
    (h₂ : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'), HEq (T.map (f ×ₘ g)) (T'.map (f ×ₘ g)))
    (h₃ : ∀ {a a' b b' : B} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f') (θ : g ⟶ g'),
      HEq (T.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) (T'.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))))
    (h₄ : ∀ a b, HEq (T.mapId (a, b)).hom (T'.mapId (a, b)).hom)
    (h₅ : ∀ {a a' a'' b b' b'' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b''),
      HEq (T.mapComp (f ×ₘ g) (f' ×ₘ g')).hom (T'.mapComp (f ×ₘ g) (f' ×ₘ g')).hom) : T = T' := by
  obtain ⟨⟨⟨⟨obj, map⟩, map₂⟩, _, _⟩, mapId, mapComp, _, _, _, _, _⟩ := T
  obtain ⟨⟨⟨⟨obj', map'⟩, map₂'⟩, _, _⟩, mapId', mapComp', _, _, _, _, _⟩ := T'
  obtain rfl : obj = obj' := funext fun x => h₁ x.1 x.2
  obtain rfl : @map = @map' := by
    funext x y f
    exact eq_of_heq (h₂ f.1 f.2)
  obtain rfl : @map₂ = @map₂' := by
    funext x y f g η
    exact eq_of_heq (h₃ η.1 η.2)
  obtain rfl : mapId = mapId' := by
    funext x
    exact Iso.ext (eq_of_heq (h₄ x.1 x.2))
  obtain rfl : @mapComp = @mapComp' := by
    funext x y z f g
    exact Iso.ext (eq_of_heq (h₅ f.1 g.1 f.2 g.2))
  rfl

/-- The identity maps are a strict symmetric monoidal homomorphism between two symmetric monoidal
structures on one bicategory exactly when the two structures are equal: no part of a symmetric
monoidal structure is left out. -/
theorem monoidalCells_refl_iff {m m' : MonoidalBicategory B}
    {s : SyllepticMonoidalBicategory m.toTensorAssociator m.pentagonator m.associahedron
      m.tensorUnit m.twoUnitors}
    {s' : SyllepticMonoidalBicategory m'.toTensorAssociator m'.pentagonator m'.associahedron
      m'.tensorUnit m'.twoUnitors}
    {h : s.syllepsis.Symmetric} {h' : s'.syllepsis.Symmetric} :
    MonoidalCells ⟨B, m', s', h'⟩ ⟨B, m, s, h⟩ (fun a => a) (fun f => f) (fun η => η) ↔
      (⟨B, m, s, h⟩ : SymMonBicat.{w₁, v₁, u₁}) = ⟨B, m', s', h'⟩ := by
  constructor
  · intro K
    obtain ⟨⟨T, α⟩, π, hπ, U, ν, p₂, p₃⟩ := m
    obtain ⟨⟨T', α'⟩, π', hπ', U', ν', p₂', p₃'⟩ := m'
    obtain rfl : T = T' := tensor_ext K.map_tensorObj K.map_tensorHom K.map_tensorMap₂
      K.map_tensorIdIso K.map_tensorMapComp
    obtain rfl : α = α' := equivalence_ext (fun x => eq_of_heq (K.map_associator x.1.1 x.1.2 x.2).1)
      (fun f => K.map_assocNat f.1.1 f.1.2 f.2)
      (fun x => eq_of_heq (K.map_associator x.1.1 x.1.2 x.2).2.1)
      (fun x => (K.map_associator x.1.1 x.1.2 x.2).2.2.1)
      (fun x => (K.map_associator x.1.1 x.1.2 x.2).2.2.2)
    obtain ⟨I, l, r⟩ := U
    obtain ⟨I', l', r'⟩ := U'
    obtain rfl : I = I' := K.map_tensorUnit
    obtain rfl : l = l' := equivalence_ext (fun a => eq_of_heq (K.map_leftUnitor a).1)
      K.map_leftUnitorNat (fun a => eq_of_heq (K.map_leftUnitor a).2.1)
      (fun a => (K.map_leftUnitor a).2.2.1) (fun a => (K.map_leftUnitor a).2.2.2)
    obtain rfl : r = r' := equivalence_ext (fun a => eq_of_heq (K.map_rightUnitor a).1)
      K.map_rightUnitorNat (fun a => eq_of_heq (K.map_rightUnitor a).2.1)
      (fun a => (K.map_rightUnitor a).2.2.1) (fun a => (K.map_rightUnitor a).2.2.2)
    obtain ⟨π, _⟩ := π
    obtain ⟨π', _⟩ := π'
    obtain rfl : π = π' := by
      funext a b c d
      exact Iso.ext (eq_of_heq (K.map_pentagonator a b c d))
    obtain ⟨ν₁, _, ν₂, _, ν₃, _⟩ := ν
    obtain ⟨ν₁', _, ν₂', _, ν₃', _⟩ := ν'
    obtain rfl : ν₁ = ν₁' := by
      funext a b
      exact Iso.ext (eq_of_heq (K.map_twoUnitors a b).1)
    obtain rfl : ν₂ = ν₂' := by
      funext a b
      exact Iso.ext (eq_of_heq (K.map_twoUnitors a b).2.1)
    obtain rfl : ν₃ = ν₃' := by
      funext a b
      exact Iso.ext (eq_of_heq (K.map_twoUnitors a b).2.2)
    obtain ⟨@⟨τ, hτ, β, H, _, _, _, _⟩, v, _, _⟩ := s
    obtain ⟨@⟨τ', hτ', β', H', _, _, _, _⟩, v', _, _⟩ := s'
    obtain rfl : τ = τ' := Supplements.SymmetricBicategory.twoUnitors_eq hτ.out.2.1 hτ.out.2.2
      hτ'.out.2.1 hτ'.out.2.2 (hτ.out.1.trans hτ'.out.1.symm)
    obtain rfl : β = β' := equivalence_ext (fun x => eq_of_heq (K.map_braiding x.1 x.2).1)
      (fun f => K.map_braidingNat f.1 f.2) (fun x => eq_of_heq (K.map_braiding x.1 x.2).2.1)
      (fun x => (K.map_braiding x.1 x.2).2.2.1) (fun x => (K.map_braiding x.1 x.2).2.2.2)
    obtain ⟨R, _, S, _⟩ := H
    obtain ⟨R', _, S', _⟩ := H'
    obtain rfl : R = R' := by
      funext a b c
      exact Iso.ext (eq_of_heq (K.map_hexagonators a b c).1)
    obtain rfl : S = S' := by
      funext a b c
      exact Iso.ext (eq_of_heq (K.map_hexagonators a b c).2)
    obtain ⟨v, _⟩ := v
    obtain ⟨v', _⟩ := v'
    obtain rfl : v = v' := by
      funext a b
      exact Iso.ext (eq_of_heq (K.map_syllepsis a b))
    rfl
  · intro e
    obtain ⟨-, -, hm, hs⟩ := SymMonBicat.mk.inj e
    obtain rfl := eq_of_heq hm
    obtain rfl := eq_of_heq hs
    exact monoidalCells_id _

end Structures

section Letters

open ChaoticSymmetric

variable {M N : Type} [Monoid M] [Monoid N]

/-- A map of the 1-cells is a strict symmetric monoidal homomorphism exactly when it preserves the
identity and the composition, the tensor product and the eight structure 1-cells. -/
theorem monoidalCells_letters_iff (t : M → M → M) (t' : N → N → N) (c : StructureCell → M)
    (c' : StructureCell → N) (φ : M → N) :
    MonoidalCells (symMonBicat t' c') (symMonBicat t c) (fun _ => MonoidalSingleObj.star _)
      (fun f => cell (φ (elt f))) (fun _ => (twoCellIso _ _).hom) ↔
      (φ 1 = 1 ∧ ∀ x y, φ (x * y) = φ x * φ y) ∧ (∀ x y, φ (t x y) = t' (φ x) (φ y)) ∧
        ∀ i, φ (c i) = c' i := by
  constructor
  · intro K
    let X : (symMonBicat t c).carrier := MonoidalSingleObj.star (ChaoticMonoid M)
    refine ⟨(bicategoryCells_chaotic_iff φ).1 K.toBicategoryCells, fun x y => congrArg elt
      (eq_of_heq (K.map_tensorHom (a := X) (a' := X) (b := X) (b' := X) (cell x) (cell y))),
      fun i => ?_⟩
    cases i
    · exact congrArg elt (eq_of_heq (K.map_associator X X X).1)
    · exact congrArg elt (eq_of_heq (K.map_associator X X X).2.1)
    · exact congrArg elt (eq_of_heq (K.map_leftUnitor X).1)
    · exact congrArg elt (eq_of_heq (K.map_leftUnitor X).2.1)
    · exact congrArg elt (eq_of_heq (K.map_rightUnitor X).1)
    · exact congrArg elt (eq_of_heq (K.map_rightUnitor X).2.1)
    · exact congrArg elt (eq_of_heq (K.map_braiding X X).1)
    · exact congrArg elt (eq_of_heq (K.map_braiding X X).2.1)
  · rintro ⟨h, ht, hc⟩
    have K : BicategoryCells (.of (symMonBicat t' c').carrier) (symMonBicat t c).carrier
        (fun _ => MonoidalSingleObj.star _) (fun f => cell (φ (elt f)))
        (fun _ => (twoCellIso _ _).hom) := (bicategoryCells_chaotic_iff φ).2 h
    have e : ∀ i, HEq (ChaoticMonoid.mk (φ (c i))) (ChaoticMonoid.mk (c' i)) := fun i =>
      heq_of_eq (congrArg ChaoticMonoid.mk (hc i))
    exact ⟨K, fun _ _ => rfl, rfl, fun _ _ => heq_of_eq (congrArg ChaoticMonoid.mk (ht _ _)),
      fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ _ _ => .rfl, fun _ _ _ => ⟨e .a, e .a', .rfl, .rfl⟩,
      fun _ _ _ => .rfl, fun _ _ _ _ => .rfl, fun _ => ⟨e .l, e .l', .rfl, .rfl⟩, fun _ => .rfl,
      fun _ => ⟨e .r, e .r', .rfl, .rfl⟩, fun _ => .rfl, fun _ _ => ⟨.rfl, .rfl, .rfl⟩,
      fun _ _ => ⟨e .b, e .b', .rfl, .rfl⟩, fun _ _ => .rfl, fun _ _ _ => ⟨.rfl, .rfl⟩,
      fun _ _ => .rfl⟩

/-- Two structures that differ in one structure 1-cell, such as the chosen inverse of the
associator, are not related by the identity maps. -/
theorem not_monoidalCells_update (t : M → M → M) (c : StructureCell → M) {i : StructureCell} {x : M}
    (hx : x ≠ c i) :
    ¬ MonoidalCells (symMonBicat t (Function.update c i x)) (symMonBicat t c)
      (fun _ => MonoidalSingleObj.star _) (fun f => cell (elt f))
      (fun _ => (twoCellIso _ _).hom) := fun K =>
  hx ((((monoidalCells_letters_iff t t c _ id).1 K).2.2 i).trans (Function.update_self i x c)).symm

end Letters

section Thin

open ThinModel

variable {P Q : Type u₁} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

/-- A monotone map between ordered commutative monoids, as a map of the symmetric monoidal
bicategories whose 1-cells are the inequalities, is a strict symmetric monoidal homomorphism
exactly when it is additive. -/
theorem monoidalCells_thin_iff (f : P →o Q) :
    MonoidalCells (symMonBicat Q) (symMonBicat P) f.monotone.functor.toPseudofunctor.obj
      f.monotone.functor.toPseudofunctor.map f.monotone.functor.toPseudofunctor.map₂ ↔
      f 0 = 0 ∧ ∀ a b, f (a + b) = f a + f b := by
  constructor
  · exact fun K => ⟨congrArg LocallyDiscrete.as K.map_tensorUnit, fun a b =>
      congrArg LocallyDiscrete.as (K.map_tensorObj ⟨a⟩ ⟨b⟩)⟩
  · rintro ⟨h0, h⟩
    have h₁ : ∀ {a b a' b' : LocallyDiscrete Q} (k : a ⟶ b) (k' : a' ⟶ b'), a = a' → b = b' →
        HEq k k' := by
      rintro a b _ _ k k' rfl rfl
      exact heq_of_eq (Subsingleton.elim _ _)
    have h₂ : ∀ {a b a' b' : LocallyDiscrete Q} {k l : a ⟶ b} {k' l' : a' ⟶ b'} (η : k ⟶ l)
        (η' : k' ⟶ l'), a = a' → b = b' → HEq η η' := by
      rintro a b _ _ k l k' l' η η' rfl rfl
      obtain rfl := Subsingleton.elim k k'
      obtain rfl := Subsingleton.elim l l'
      exact heq_of_eq (Subsingleton.elim _ _)
    have e : ∀ {x y : Q}, x = y → (⟨x⟩ : LocallyDiscrete Q) = ⟨y⟩ := congrArg LocallyDiscrete.mk
    have e₂ : ∀ a b : P, (⟨f (a + b)⟩ : LocallyDiscrete Q) = ⟨f a + f b⟩ := fun a b => e (h a b)
    have e₃ : ∀ a b c : P, (⟨f (a + b + c)⟩ : LocallyDiscrete Q) = ⟨f a + f b + f c⟩ :=
      fun a b c => e (by rw [h, h])
    have e₃' : ∀ a b c : P, (⟨f (a + (b + c))⟩ : LocallyDiscrete Q) = ⟨f a + (f b + f c)⟩ :=
      fun a b c => e (by rw [h, h])
    have el : ∀ a : P, (⟨f (0 + a)⟩ : LocallyDiscrete Q) = ⟨0 + f a⟩ := fun a => e (by rw [h, h0])
    have er : ∀ a : P, (⟨f (a + 0)⟩ : LocallyDiscrete Q) = ⟨f a + 0⟩ := fun a => e (by rw [h, h0])
    let F : StrictPseudofunctor (LocallyDiscrete P) (LocallyDiscrete Q) := .mk' {
      __ := f.monotone.functor.toPseudofunctor.toPrelaxFunctor
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _
      map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
      map₂_whisker_right _ _ := Subsingleton.elim _ _
      map₂_left_unitor _ := Subsingleton.elim _ _
      map₂_right_unitor _ := Subsingleton.elim _ _
      map₂_associator _ _ _ := Subsingleton.elim _ _ }
    exact {
      exists_strictPseudofunctor := ⟨F, rfl⟩
      map_tensorObj _ _ := e₂ _ _
      map_tensorUnit := e h0
      map_tensorHom _ _ := h₁ _ _ (e₂ _ _) (e₂ _ _)
      map_tensorMap₂ _ _ := h₂ _ _ (e₂ _ _) (e₂ _ _)
      map_tensorIdIso _ _ := h₂ _ _ (e₂ _ _) (e₂ _ _)
      map_tensorMapComp _ _ _ _ := h₂ _ _ (e₂ _ _) (e₂ _ _)
      map_associator _ _ _ := ⟨h₁ _ _ (e₃ _ _ _) (e₃' _ _ _), h₁ _ _ (e₃' _ _ _) (e₃ _ _ _),
        h₂ _ _ (e₃ _ _ _) (e₃ _ _ _), h₂ _ _ (e₃' _ _ _) (e₃' _ _ _)⟩
      map_assocNat _ _ _ := h₂ _ _ (e₃ _ _ _) (e₃' _ _ _)
      map_pentagonator a b c d := h₂ _ _
        (e (show f (a.as + b.as + c.as + d.as) = f a.as + f b.as + f c.as + f d.as by
          rw [h, h, h]))
        (e (show f (a.as + (b.as + (c.as + d.as))) = f a.as + (f b.as + (f c.as + f d.as)) by
          rw [h, h, h]))
      map_leftUnitor _ := ⟨h₁ _ _ (el _) rfl, h₁ _ _ rfl (el _), h₂ _ _ (el _) (el _),
        h₂ _ _ rfl rfl⟩
      map_leftUnitorNat _ := h₂ _ _ (el _) rfl
      map_rightUnitor _ := ⟨h₁ _ _ (er _) rfl, h₁ _ _ rfl (er _), h₂ _ _ (er _) (er _),
        h₂ _ _ rfl rfl⟩
      map_rightUnitorNat _ := h₂ _ _ (er _) rfl
      map_twoUnitors a b := ⟨
        h₂ _ _ (e (show f (0 + a.as + b.as) = 0 + f a.as + f b.as by rw [h, h, h0])) (e₂ _ _),
        h₂ _ _ (e (show f (a.as + 0 + b.as) = f a.as + 0 + f b.as by rw [h, h, h0])) (e₂ _ _),
        h₂ _ _ (e (show f (a.as + b.as + 0) = f a.as + f b.as + 0 by rw [h, h, h0]))
          (e (show f (a.as + b.as) = f a.as + f b.as from h _ _))⟩
      map_braiding _ _ := ⟨h₁ _ _ (e₂ _ _) (e₂ _ _), h₁ _ _ (e₂ _ _) (e₂ _ _),
        h₂ _ _ (e₂ _ _) (e₂ _ _), h₂ _ _ (e₂ _ _) (e₂ _ _)⟩
      map_braidingNat _ _ := h₂ _ _ (e₂ _ _) (e₂ _ _)
      map_hexagonators _ _ _ := ⟨h₂ _ _ (e₃ _ _ _) (e₃' _ _ _), h₂ _ _ (e₃' _ _ _) (e₃ _ _ _)⟩
      map_syllepsis _ _ := h₂ _ _ (e₂ _ _) (e₂ _ _) }

end Thin

section Deloop

open DeloopFour

/-- Multiplication by `k` on the 2-cells is a strict symmetric monoidal homomorphism between two
double deloopings of `ℤ/4` exactly when it carries the structure constants of the first, `p` for
the pentagonator, `m` for the middle 2-unitor and `y` for the second hexagonator, to those of the
second. -/
theorem monoidalCells_deloop_iff (p m y p' m' y' k : ZMod 4) :
    MonoidalCells (sym p' m' y') (sym p m y) (scale k).obj (scale k).map (scale k).map₂ ↔
      k * p = p' ∧ k * m = m' ∧ k * y = y' := by
  constructor
  · intro K
    have hm : ∀ p m y : ZMod 4, val ((sym p m y).monoidal.twoUnitors.mu pt pt).hom = -m := by
      decide +kernel
    have h : k * val ((sym p m y).monoidal.twoUnitors.mu pt pt).hom =
        val ((sym p' m' y').monoidal.twoUnitors.mu pt pt).hom :=
      eq_of_heq (K.map_twoUnitors pt pt).2.1
    rw [hm, hm, mul_neg, neg_inj] at h
    exact ⟨eq_of_heq (K.map_pentagonator pt pt pt pt), h, eq_of_heq (K.map_hexagonators pt pt pt).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have K : BicategoryCells (.of Deloop) Deloop (scale k).obj (scale k).map (scale k).map₂ :=
      (bicategoryCells_deloop_iff fun x => k * x).2 (mul_add k)
    refine ⟨K, fun _ _ => rfl, rfl, fun _ _ => HEq.rfl, fun η θ => heq_of_eq (mul_add k _ _),
      fun _ _ => heq_of_eq (mul_zero k), fun _ _ _ _ => heq_of_eq (mul_zero k),
      fun a b c => ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_, heq_of_eq ?_⟩,
      fun _ _ _ => heq_of_eq (mul_zero k), fun _ _ _ _ => HEq.rfl,
      fun a => ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_, heq_of_eq ?_⟩, fun _ => heq_of_eq (mul_zero k),
      fun a => ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_, heq_of_eq ?_⟩, fun _ => heq_of_eq (mul_zero k),
      fun a b => ⟨heq_of_eq ?_, heq_of_eq ?_, heq_of_eq ?_⟩,
      fun a b => ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_, heq_of_eq ?_⟩,
      fun _ _ => heq_of_eq (mul_zero k), fun a b c => ⟨heq_of_eq ?_, HEq.rfl⟩,
      fun a b => heq_of_eq ?_⟩ <;> clear K <;> (obtain rfl : a = pt := rfl) <;>
      (try obtain rfl : b = pt := rfl) <;> (try obtain rfl : c = pt := rfl) <;>
      change val (a := pt) (b := pt) _ = val (a := pt) (b := pt) _ <;> revert p m y k <;>
      decide +kernel

/-- Inversion in `ℤ/4` is a strict symmetric monoidal homomorphism. -/
theorem monoidalCells_neg :
    MonoidalCells (sym 0 0 0) (sym 0 0 0) (scale (-1)).obj (scale (-1)).map (scale (-1)).map₂ :=
  (monoidalCells_deloop_iff 0 0 0 0 0 0 (-1)).2 ⟨rfl, rfl, rfl⟩

end Deloop

/-! ### Bordisms -/

section Pieces

variable {m : ℕ}

/-- A number stands for the bicategory of closed oriented manifolds of that dimension, and for this
bicategory with the disjoint union. -/
theorem ofNat_eq (m : ℕ) : ((m : Bicat.{1, 1, 1}) : Type 1) = ClosedOrientedManifold m ∧
    (m : SymMonBicat.{1, 1, 1}).carrier = ClosedOrientedManifold m :=
  ⟨rfl, rfl⟩

/-- For a strict homomorphism to a bordism bicategory, the bordism of a composite is a gluing of
the bordisms of its factors, along their inclusions. -/
theorem isGluing_inl_inr {C : Type 1} [Bicategory.{1, 1} C] {obj : C → ClosedOrientedManifold m}
    {hom : ∀ {a b : C}, (a ⟶ b) → BordismB (obj a) (obj b)}
    {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
    (K : BicategoryCells m C obj hom hom₂) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    IsGluing (hom f) (hom g) (hom (f ≫ g)) (K.inl f g) (K.inr f g) := by
  have e : hom (f ≫ g) = glue (hom f) (hom g) := K.hom_comp f g
  have hl : HEq (K.inl f g) (glueL (hom f) (hom g)) := cast_heq _ _
  have hr : HEq (K.inr f g) (glueR (hom f) (hom g)) := cast_heq _ _
  generalize K.inl f g = i at *
  generalize K.inr f g = j at *
  generalize hom (f ≫ g) = S at *
  subst e
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  exact isGluing_glueL_glueR _ _

/-- For a strict symmetric monoidal homomorphism to a bordism bicategory, the points of the bordism
of `f ⊗ g` are those of the bordism of `f` and those of the bordism of `g`. -/
theorem bijective_sumInl_sumInr {M : SymMonBicat.{1, 1, 1}}
    {obj : M.carrier → ClosedOrientedManifold m}
    {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
    {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
    (K : MonoidalCells m M obj hom hom₂) {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    Function.Bijective (Sum.elim (K.sumInl f g) (K.sumInr f g)) := by
  have key : ∀ {α β γ : Type} (e : γ = (α ⊕ β)) (hl : (α → α ⊕ β) = (α → γ))
      (hr : (β → α ⊕ β) = (β → γ)),
      Function.Bijective (Sum.elim (cast hl Sum.inl) (cast hr Sum.inr)) := by
    rintro α β γ rfl hl hr
    exact Sum.elim_inl_inr (α := α) (β := β) ▸ Function.bijective_id
  exact key (K.carrier_tensorHom f g) _ _

end Pieces

end BordismB.BicategorySanity
