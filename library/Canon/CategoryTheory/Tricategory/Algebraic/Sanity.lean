import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.CategoryTheory.Tricategory.Gray.Sanity
import Canon.Lemmas.Tricategory.UnitPseudofunctor

/-!
# Tests for tricategories

* The terminal bicategory `LocallyDiscrete (Discrete PUnit)`, out of which the identity
  pseudofunctors go, has one object, one 1-morphism and one 2-morphism.
* The helpers of `AlgebraicTricategory`: the product and the rebracketing of pseudofunctors and
  the pasting of squares are those of the monoidal bicategories of this library, and the
  composite pseudofunctors have the expected values.
* In general: the identity pseudofunctor sends the identity to a 2-morphism isomorphic to an
  identity, and the components of the associator and of the two unitors are equivalences.
* `ofData`: tricategory data whose identities are given as objects, with a pentagonator and
  unit cells satisfying the associahedron and the two unit prisms, form an
  `AlgebraicTricategory` with constant identity pseudofunctors and the same cells, and every
  tricategory with constant identity pseudofunctors is of this form; the axioms `Associahedron`
  and `UnitPrisms` are the associahedron and the two unit prisms of that earlier form.
* Examples: the tricategory `T_D̂` of the trivial defect TQFT on two labels over `ℚ`, whose
  3-morphisms are rational numbers and whose pentagonator and unit cells are identities, and a
  second tricategory on the same data whose pentagonator and unit cells are the weights `1`
  and `2` of the objects.
* Non-examples on the data of `T_D̂`: a family of pentagonator cells that is a modification
  and fails the associahedron; unit cells that fail the first, the second or both unit axioms
  against the weighted pentagonator.
* Over the double delooping `B²ℤ` of the integers, whose 3-morphisms are integers: with the
  tensor homomorphism `tensor c φ` as composition, a constant family `p` of pentagonator cells
  satisfies the associahedron exactly when `p - φ p = 2 (φ c - c)`, and constant unit cells
  `μ = m`, `λ = l`, `ρ = r` satisfy the unit axioms exactly when `p + 3c = l` and `p + c = r`.
  `doubleDeloop` is the resulting tricategory with one object, a monoidal bicategory whose
  tensor product is not strict.
* Non-examples over `B²ℤ` with two objects: cells that have the right value only on composites
  returning to their starting object fail each of the three axioms.
* Weights: for an additive function on the 3-morphisms of any tricategory that vanishes on the
  other constraint cells, the values on the pentagonator are a 4-cocycle and do not change along
  2-morphisms, and with those on the middle unit cells they give those on the other unit cells.
-/

namespace CategoryTheory.AlgebraicTricategorySanity

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w v u u₀

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.AlgebraicTricategory
open TricategoryGrayRouteModels (Two twoScalTricategoryData pentagonator twoUnitors
  twistPentagonator twistTwoUnitors badPentagonator)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Terminal

/-- The terminal bicategory has only the object `pt`. -/
theorem eq_pt (x : LocallyDiscrete (Discrete PUnit.{1})) : x = pt :=
  rfl

/-- The terminal bicategory has only one 1-morphism. -/
theorem pt_hom_eq (f g : (pt : LocallyDiscrete (Discrete PUnit.{1})) ⟶ pt) : f = g := by
  obtain ⟨⟨⟨_⟩⟩⟩ := f
  obtain ⟨⟨⟨_⟩⟩⟩ := g
  rfl

/-- The terminal bicategory has only one 2-morphism. -/
theorem pt_hom₂_eq {f g : (pt : LocallyDiscrete (Discrete PUnit.{1})) ⟶ pt} (η θ : f ⟶ g) :
    η = θ := by
  obtain ⟨⟨_⟩⟩ := η
  obtain ⟨⟨_⟩⟩ := θ
  rfl

end Terminal

section Helpers

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The product of two pseudofunctors is the product `Pseudofunctor.prod` used for monoidal
bicategories. -/
theorem prodMap_eq_prod (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) : prodMap F G = F.prod G :=
  rfl

/-- The product of two pseudofunctors acts on objects componentwise. -/
theorem prodMap_obj (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) (x : A) (y : B) :
    (prodMap F G).obj (x, y) = (F.obj x, G.obj y) :=
  rfl

/-- The product of two pseudofunctors acts on 1-morphisms componentwise. -/
theorem prodMap_map (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) {x x' : A} {y y' : B} (f : x ⟶ x')
    (g : y ⟶ y') : (prodMap F G).map (f ×ₘ g) = F.map f ×ₘ G.map g :=
  rfl

/-- The rebracketing of a triple product is the one used for monoidal bicategories. -/
theorem prodAssoc_eq_associator :
    prodAssoc A B C = (Bicategory.Prod.reassoc A B C).toPseudofunctor :=
  rfl

/-- The rebracketing sends `((x, y), z)` to `(x, (y, z))`. -/
theorem prodAssoc_obj (x : A) (y : B) (z : C) : (prodAssoc A B C).obj ((x, y), z) = (x, (y, z)) :=
  rfl

/-- The pasting of two squares is the one used for monoidal bicategories. -/
theorem pasteNat_eq_pasteNat {a b c a' b' c' : A} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) : AlgebraicTricategory.pasteNat n₁ n₂ = Bicategory.pasteNat n₁ n₂ :=
  rfl

/-- The square of an identity transformation is the composite of the right unitor and the
inverse left unitor. -/
theorem idNat_hom {a b : A} (f : a ⟶ b) :
    (AlgebraicTricategory.idNat f).hom = (ρ_ f).hom ≫ (λ_ f).inv :=
  rfl

end Helpers

section General

variable (T : AlgebraicTricategory.{w, v, u, u₀}) {a b c d : T.Obj}

/-- The identity pseudofunctor sends the identity 1-morphism of the terminal bicategory to a
2-morphism `I_a ⟶ I_a` isomorphic to the identity. -/
theorem nonempty_idHom_iso (a : T.Obj) : Nonempty (idHom T.id a ≅ 𝟙 (idObj T.id a)) :=
  ⟨(T.id a).mapId pt⟩

/-- The source of the associator sends `((f, g), h)` to `(f ⊗ g) ⊗ h`. -/
theorem assocSource_obj (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) :
    (assocSource T.comp a b c d).obj ((f, g), h) = compObj T.comp (compObj T.comp f g) h :=
  rfl

/-- The target of the associator sends `((f, g), h)` to `f ⊗ (g ⊗ h)`. -/
theorem assocTarget_obj (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) :
    (assocTarget T.comp a b c d).obj ((f, g), h) = compObj T.comp f (compObj T.comp g h) :=
  rfl

/-- The source of the left unitor sends `f` to `I_a ⊗ f`. -/
theorem idComp_obj (f : T.Hom a b) :
    (idComp T.comp T.id a b).obj f = compObj T.comp (idObj T.id a) f :=
  rfl

/-- The source of the left unitor sends a 2-morphism `x` to the composite of the value of
`I_a` at the identity with `x`. -/
theorem idComp_map {f f' : T.Hom a b} (x : f ⟶ f') :
    (idComp T.comp T.id a b).map x = compHom T.comp (idHom T.id a) x :=
  rfl

/-- The source of the right unitor sends `f` to `f ⊗ I_b`. -/
theorem compId_obj (f : T.Hom a b) :
    (compId T.comp T.id a b).obj f = compObj T.comp f (idObj T.id b) :=
  rfl

/-- The source of the right unitor sends a 2-morphism `x` to the composite of `x` with the
value of `I_b` at the identity. -/
theorem compId_map {f f' : T.Hom a b} (x : f ⟶ f') :
    (compId T.comp T.id a b).map x = compHom T.comp x (idHom T.id b) :=
  rfl

/-- The components of the associator of a tricategory are equivalences: the component of the
inverse transformation is an inverse up to invertible 3-morphisms. -/
theorem assocApp_inverse (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) :
    Nonempty (𝟙 _ ≅ assocApp T.associator f g h ≫ (T.associator a b c d).inv.app ((f, g), h)) ∧
      Nonempty ((T.associator a b c d).inv.app ((f, g), h) ≫ assocApp T.associator f g h ≅
        𝟙 _) :=
  ⟨⟨{ hom := (T.associator a b c d).unit.hom.as.app ((f, g), h)
      inv := (T.associator a b c d).unit.inv.as.app ((f, g), h)
      hom_inv_id := congrArg (fun m => m.as.app ((f, g), h)) (T.associator a b c d).unit.hom_inv_id
      inv_hom_id :=
        congrArg (fun m => m.as.app ((f, g), h)) (T.associator a b c d).unit.inv_hom_id }⟩,
    ⟨{ hom := (T.associator a b c d).counit.hom.as.app ((f, g), h)
       inv := (T.associator a b c d).counit.inv.as.app ((f, g), h)
       hom_inv_id :=
        congrArg (fun m => m.as.app ((f, g), h)) (T.associator a b c d).counit.hom_inv_id
       inv_hom_id :=
        congrArg (fun m => m.as.app ((f, g), h)) (T.associator a b c d).counit.inv_hom_id }⟩⟩

/-- The components `I_a ⊗ f ⟶ f` of the left unitor of a tricategory are equivalences. -/
theorem lApp_inverse (f : T.Hom a b) :
    Nonempty (𝟙 _ ≅ lApp T.leftUnitor f ≫ (T.leftUnitor a b).inv.app f) ∧
      Nonempty ((T.leftUnitor a b).inv.app f ≫ lApp T.leftUnitor f ≅ 𝟙 f) :=
  ⟨⟨{ hom := (T.leftUnitor a b).unit.hom.as.app f
      inv := (T.leftUnitor a b).unit.inv.as.app f
      hom_inv_id := congrArg (fun m => m.as.app f) (T.leftUnitor a b).unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app f) (T.leftUnitor a b).unit.inv_hom_id }⟩,
    ⟨{ hom := (T.leftUnitor a b).counit.hom.as.app f
       inv := (T.leftUnitor a b).counit.inv.as.app f
       hom_inv_id := congrArg (fun m => m.as.app f) (T.leftUnitor a b).counit.hom_inv_id
       inv_hom_id := congrArg (fun m => m.as.app f) (T.leftUnitor a b).counit.inv_hom_id }⟩⟩

/-- The components `f ⊗ I_b ⟶ f` of the right unitor of a tricategory are equivalences. -/
theorem rApp_inverse (f : T.Hom a b) :
    Nonempty (𝟙 _ ≅ rApp T.rightUnitor f ≫ (T.rightUnitor a b).inv.app f) ∧
      Nonempty ((T.rightUnitor a b).inv.app f ≫ rApp T.rightUnitor f ≅ 𝟙 f) :=
  ⟨⟨{ hom := (T.rightUnitor a b).unit.hom.as.app f
      inv := (T.rightUnitor a b).unit.inv.as.app f
      hom_inv_id := congrArg (fun m => m.as.app f) (T.rightUnitor a b).unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app f) (T.rightUnitor a b).unit.inv_hom_id }⟩,
    ⟨{ hom := (T.rightUnitor a b).counit.hom.as.app f
       inv := (T.rightUnitor a b).counit.inv.as.app f
       hom_inv_id := congrArg (fun m => m.as.app f) (T.rightUnitor a b).counit.hom_inv_id
       inv_hom_id := congrArg (fun m => m.as.app f) (T.rightUnitor a b).counit.inv_hom_id }⟩⟩

end General

section Link

/-- Tricategory data whose identities are given as objects, with a pentagonator and unit cells
that satisfy the associahedron and the two unit prisms, form a tricategory whose identities are
the constant pseudofunctors at these objects, with the same composition, associator, unitor
components, pentagonator and unit cells. -/
def ofData (S : TricategoryData.{w, v, u, u₀}) (π : S.Pentagonator) (hπ : π.Associahedron)
    (ν : S.TwoUnitors) (h₂ : ν.UnitPrism₂ π) (h₃ : ν.UnitPrism₃ π) :
    AlgebraicTricategory.{w, v, u, u₀} where
  Obj := S.Obj
  Hom := S.Hom
  comp := S.comp
  id a := Pseudofunctor.constPt (S.id a)
  associator := S.associator
  leftUnitor := S.leftUnitorPt
  rightUnitor := S.rightUnitorPt
  pentagonator := π.app
  pentagonator_naturality := π.naturality
  middleUnit := ν.middleApp
  middleUnit_naturality := ν.middle_naturality
  leftUnit := ν.leftApp
  leftUnit_naturality := ν.left_naturality
  rightUnit := ν.rightApp
  rightUnit_naturality := ν.right_naturality
  associahedron := hπ
  unitPrisms := ⟨h₂, h₃⟩

variable (S : TricategoryData.{w, v, u, u₀}) (π : S.Pentagonator) (hπ : π.Associahedron)
  (ν : S.TwoUnitors) (h₂ : ν.UnitPrism₂ π) (h₃ : ν.UnitPrism₃ π) {a b c d e : S.Obj}

/-- `ofData` keeps the composition pseudofunctors. -/
theorem ofData_comp (a b c : S.Obj) : (ofData S π hπ ν h₂ h₃).comp a b c = S.comp a b c :=
  rfl

/-- The identity 1-morphism of `ofData S π hπ ν h₂ h₃` at `a` is the unit object of `S` at
`a`. -/
theorem ofData_idObj (a : S.Obj) : idObj (ofData S π hπ ν h₂ h₃).id a = S.id a :=
  rfl

/-- The identity pseudofunctor of `ofData S π hπ ν h₂ h₃` sends the identity to the identity
2-morphism of the unit object. -/
theorem ofData_idHom (a : S.Obj) : idHom (ofData S π hπ ν h₂ h₃).id a = 𝟙 (S.id a) :=
  rfl

/-- The associator components of `ofData S π hπ ν h₂ h₃` are those of `S`. -/
theorem ofData_assocApp (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d) :
    assocApp (ofData S π hπ ν h₂ h₃).associator f g h = S.assocApp f g h :=
  rfl

/-- The naturality squares of the associator of `ofData S π hπ ν h₂ h₃` are those of `S`. -/
theorem ofData_assocNat {f f' : S.Hom a b} {g g' : S.Hom b c} {h h' : S.Hom c d}
    (x : f ⟶ f') (y : g ⟶ g') (z : h ⟶ h') :
    assocNat (ofData S π hπ ν h₂ h₃).associator x y z = S.assocNat x y z :=
  rfl

/-- The left unitor components of `ofData S π hπ ν h₂ h₃` are those of `S`. -/
theorem ofData_lApp (f : S.Hom a b) :
    lApp (ofData S π hπ ν h₂ h₃).leftUnitor f = S.lApp f :=
  rfl

/-- The right unitor components of `ofData S π hπ ν h₂ h₃` are those of `S`. -/
theorem ofData_rApp (f : S.Hom a b) :
    rApp (ofData S π hπ ν h₂ h₃).rightUnitor f = S.rApp f :=
  rfl

/-- The naturality squares of the left unitor of `ofData S π hπ ν h₂ h₃` are those of `S`. -/
theorem ofData_lNat {f f' : S.Hom a b} (x : f ⟶ f') :
    lNat (ofData S π hπ ν h₂ h₃).leftUnitor x = S.lNat x :=
  rfl

/-- The naturality squares of the right unitor of `ofData S π hπ ν h₂ h₃` are those of `S`. -/
theorem ofData_rNat {f f' : S.Hom a b} (x : f ⟶ f') :
    rNat (ofData S π hπ ν h₂ h₃).rightUnitor x = S.rNat x :=
  rfl

/-- The pentagonator cells of `ofData S π hπ ν h₂ h₃` are those of `π`. -/
theorem ofData_pentagonator (A : S.Hom a b) (B : S.Hom b c) (C : S.Hom c d) (D : S.Hom d e) :
    (ofData S π hπ ν h₂ h₃).pentagonator A B C D = π.app A B C D :=
  rfl

/-- The axiom on composites of five is the associahedron of a pentagonator on tricategory data
with unit objects. -/
theorem associahedron_iff (S : TricategoryData.{w, v, u, u₀}) (π : S.Pentagonator) :
    Associahedron (comp := S.comp) (associator := S.associator) π.app ↔ π.Associahedron :=
  Iff.rfl

/-- The two unit axioms are the two unit prisms of 2-unitors on tricategory data with unit
objects. -/
theorem unitPrisms_iff (S : TricategoryData.{w, v, u, u₀}) (π : S.Pentagonator)
    (ν : S.TwoUnitors) :
    UnitPrisms (comp := S.comp) (id := fun a => Pseudofunctor.constPt (S.id a))
        (associator := S.associator) (leftUnitor := S.leftUnitorPt)
        (rightUnitor := S.rightUnitorPt) π.app ν.middleApp ν.leftApp ν.rightApp ↔
      ν.UnitPrism₂ π ∧ ν.UnitPrism₃ π :=
  Iff.rfl

end Link

section Converse

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c) (I : ∀ a, Hom a a)

/-- A left unitor for the constant identity pseudofunctors at `I`, as an adjoint equivalence out of
`f ↦ I a ⊗ f` with the same cells. -/
def leftUnitorOfConst (a b : Obj)
    (e : Bicategory.Equivalence (idComp comp (fun a => Pseudofunctor.constPt (I a)) a b)
      (Pseudofunctor.id (Hom a b))) :
    Bicategory.Equivalence
      ((Bicategory.Prod.sectR (I a) (Hom a b)).toPseudofunctor.comp (comp a a b))
      (Pseudofunctor.id (Hom a b)) :=
  Pseudofunctor.copyEquivalence
    (F := idComp comp (fun a => Pseudofunctor.constPt (I a)) a b)
    (mapId' := ((Bicategory.Prod.sectR (I a) (Hom a b)).toPseudofunctor.comp (comp a a b)).mapId)
    (mapComp' :=
      ((Bicategory.Prod.sectR (I a) (Hom a b)).toPseudofunctor.comp (comp a a b)).mapComp)
    (fun f => by
      ext
      refine Eq.trans (b := ((comp a a b).mapId (I a, f)).hom) ?_ ?_
      · show (comp a a b).map₂ (𝟙 (𝟙 (I a, f))) ≫ ((comp a a b).mapId (I a, f)).hom = _
        rw [PrelaxFunctor.map₂_id, Category.id_comp]
      · show _ = (comp a a b).map₂ (𝟙 (𝟙 (I a, f))) ≫ (comp a a b).map₂ (𝟙 (𝟙 (I a, f))) ≫
          ((comp a a b).mapId (I a, f)).hom
        rw [PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp])
    (fun x y => by
      ext
      refine Eq.trans ?_ (b := (comp a a b).map₂
          (𝟙 ((Bicategory.Prod.sectR (I a) (Hom a b)).map (x ≫ y))) ≫
        (((Bicategory.Prod.sectR (I a) (Hom a b)).toPseudofunctor.comp
            (comp a a b)).mapComp x y).hom) rfl
      rw [PrelaxFunctor.map₂_id]
      exact (Category.id_comp _).symm) e

/-- A right unitor for the constant identity pseudofunctors at `I`, as an adjoint equivalence out of
`f ↦ f ⊗ I b` with the same cells. -/
def rightUnitorOfConst (a b : Obj)
    (e : Bicategory.Equivalence (compId comp (fun a => Pseudofunctor.constPt (I a)) a b)
      (Pseudofunctor.id (Hom a b))) :
    Bicategory.Equivalence
      ((Bicategory.Prod.sectL (Hom a b) (I b)).toPseudofunctor.comp (comp a b b))
      (Pseudofunctor.id (Hom a b)) :=
  Pseudofunctor.copyEquivalence
    (F := compId comp (fun a => Pseudofunctor.constPt (I a)) a b)
    (mapId' := ((Bicategory.Prod.sectL (Hom a b) (I b)).toPseudofunctor.comp (comp a b b)).mapId)
    (mapComp' :=
      ((Bicategory.Prod.sectL (Hom a b) (I b)).toPseudofunctor.comp (comp a b b)).mapComp)
    (fun f => by
      ext
      refine Eq.trans (b := ((comp a b b).mapId (f, I b)).hom) ?_ ?_
      · show (comp a b b).map₂ (𝟙 (𝟙 (f, I b))) ≫ ((comp a b b).mapId (f, I b)).hom = _
        rw [PrelaxFunctor.map₂_id, Category.id_comp]
      · show _ = (comp a b b).map₂ (𝟙 (𝟙 (f, I b))) ≫ (comp a b b).map₂ (𝟙 (𝟙 (f, I b))) ≫
          ((comp a b b).mapId (f, I b)).hom
        rw [PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp])
    (fun x y => by
      ext
      have e : (λ_ (𝟙 (I b))).inv = (ρ_ (𝟙 (I b))).inv := unitors_inv_equal
      refine Eq.trans ?_ (b := (comp a b b).map₂
          (𝟙 ((Bicategory.Prod.sectL (Hom a b) (I b)).map (x ≫ y))) ≫
        (comp a b b).map₂ (𝟙 (x ≫ y) ×ₘ (ρ_ (𝟙 (I b))).inv) ≫
        ((comp a b b).mapComp (x ×ₘ 𝟙 (I b)) (y ×ₘ 𝟙 (I b))).hom) rfl
      rw [PrelaxFunctor.map₂_id, ← e]
      exact (Category.id_comp _).symm) e

/-- Every tricategory whose identity pseudofunctors are constant is `ofData` of data with unit
objects, with a pentagonator and unit cells. -/
theorem exists_eq_ofData (T : AlgebraicTricategory.{w, v, u, u₀}) (I : ∀ a, T.Hom a a)
    (h : T.id = fun a => Pseudofunctor.constPt (I a)) :
    ∃ S π hπ ν h₂ h₃, T = ofData S π hπ ν h₂ h₃ := by
  have left (S : TricategoryData.{w, v, u, u₀}) (a b)
      (e : Bicategory.Equivalence (S.idCompPt a b) (Pseudofunctor.id (S.Hom a b)))
      (he : S.leftUnitor a b = leftUnitorOfConst S.comp S.id a b e) : e = S.leftUnitorPt a b := by
    rw [TricategoryData.leftUnitorPt, he]
    rfl
  have right (S : TricategoryData.{w, v, u, u₀}) (a b)
      (e : Bicategory.Equivalence (S.compIdPt a b) (Pseudofunctor.id (S.Hom a b)))
      (he : S.rightUnitor a b = rightUnitorOfConst S.comp S.id a b e) :
      e = S.rightUnitorPt a b := by
    rw [TricategoryData.rightUnitorPt, he]
    rfl
  obtain ⟨Obj, Hom, comp, id, assoc, lU, rU, π, hπ, μ, hμ, l, hl, ρ, hρ, h₁, h₂⟩ := T
  change ∀ a, Hom a a at I
  change id = fun a => Pseudofunctor.constPt (I a) at h
  subst h
  let S (l' r') : TricategoryData.{w, v, u, u₀} := ⟨Obj, Hom, comp, I, assoc, l', r'⟩
  obtain ⟨l', r', hL, hR⟩ : ∃ l' r', lU = (S l' r').leftUnitorPt ∧ rU = (S l' r').rightUnitorPt :=
    ⟨fun a b => leftUnitorOfConst comp I a b (lU a b),
      fun a b => rightUnitorOfConst comp I a b (rU a b),
      funext₂ fun a b => left (S _ _) a b _ rfl, funext₂ fun a b => right (S _ _) a b _ rfl⟩
  subst hL hR
  exact ⟨S l' r', ⟨@π, @hπ⟩, h₁, ⟨@l, @hl, @μ, @hμ, @ρ, @hρ⟩, h₂.1, h₂.2, rfl⟩

end Converse

section Examples

/-- The tricategory `T_D̂` of the trivial defect TQFT, for two labels over `ℚ`: two objects,
one 1-morphism and one 2-morphism between any two objects, and the rational numbers as
3-morphisms. -/
def trivialDefect : AlgebraicTricategory.{0, 0, 0, 0} :=
  ofData (twoScalTricategoryData ℚ) pentagonator
    (TricategoryGrayRouteModels.twoScalPentagonator_associahedron ℚ) twoUnitors
    (TricategoryGrayRouteModels.twoScalTwoUnitors_unitPrism₂ ℚ)
    (TricategoryGrayRouteModels.twoScalTwoUnitors_unitPrism₃ ℚ)

/-- `T_D̂` has two distinct objects. -/
theorem trivialDefect_obj_ne : (Two.a : trivialDefect.Obj) ≠ Two.b :=
  TricategoryGrayRouteModels.a_ne_b

/-- The 3-morphisms of `T_D̂` are not all identities: the identity 2-morphism of each identity
1-morphism has the 3-endomorphism `2`. -/
theorem trivialDefect_threeCell (x : trivialDefect.Obj) :
    ∃ φ : 𝟙 (idObj trivialDefect.id x) ⟶ 𝟙 (idObj trivialDefect.id x),
      φ ≠ 𝟙 (𝟙 (idObj trivialDefect.id x)) :=
  ⟨(2 : ℚ), fun h => absurd h (show ¬ ((2 : ℚ) = 1) by norm_num)⟩

/-- The pentagonator cells of `T_D̂` are identities: the rational number `1`. -/
theorem trivialDefect_pentagonator {p q r s t : trivialDefect.Obj} (A : trivialDefect.Hom p q)
    (B : trivialDefect.Hom q r) (C : trivialDefect.Hom r s) (D : trivialDefect.Hom s t) :
    (show ℚ from (trivialDefect.pentagonator A B C D).hom) = 1 :=
  TricategoryGrayRouteModels.scalIso_hom ℚ _ _

/-- The unit cells `μ`, `λ`, `ρ` of `T_D̂` are identities: the rational number `1`. -/
theorem trivialDefect_unit {p q r : trivialDefect.Obj} (A : trivialDefect.Hom p q)
    (B : trivialDefect.Hom q r) :
    (show ℚ from (trivialDefect.middleUnit A B).hom) = 1 ∧
      (show ℚ from (trivialDefect.leftUnit A B).hom) = 1 ∧
      (show ℚ from (trivialDefect.rightUnit A B).hom) = 1 :=
  ⟨TricategoryGrayRouteModels.scalIso_hom ℚ _ _,
    TricategoryGrayRouteModels.scalIso_hom ℚ _ _,
    TricategoryGrayRouteModels.scalIso_hom ℚ _ _⟩

/-- A second tricategory on the objects, morphisms, composition, identities, associator and
unitors of `T_D̂`, whose pentagonator and unit cells are the weights of the objects, `1` at the
first and `2` at the second. -/
def weighted : AlgebraicTricategory.{0, 0, 0, 0} :=
  ofData (twoScalTricategoryData ℚ) twistPentagonator
    TricategoryGrayRouteModels.twistPentagonator_associahedron twistTwoUnitors
    TricategoryGrayRouteModels.twistTwoUnitors_unitPrism₂
    TricategoryGrayRouteModels.twistTwoUnitors_unitPrism₃

/-- The weighted tricategory has the composition of `T_D̂`. -/
theorem weighted_comp : weighted.comp = trivialDefect.comp :=
  rfl

/-- The weighted tricategory has the identities of `T_D̂`. -/
theorem weighted_id : weighted.id = trivialDefect.id :=
  rfl

/-- A pentagonator cell of the weighted tricategory is the rational number `2`, not an
identity. -/
theorem weighted_pentagonator :
    (show ℚ from (weighted.pentagonator (a := Two.a) (b := Two.b) (c := Two.a) (d := Two.b)
      (e := Two.a) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩).hom) = 2 :=
  rfl

/-- Unit cells of the weighted tricategory: `μ` and `ρ` at `a ⟶ b ⟶ a` are `2`, and `λ` there
is `1`. -/
theorem weighted_unit :
    (show ℚ from (weighted.middleUnit (a := Two.a) (b := Two.b) (c := Two.a) ⟨⟩ ⟨⟩).hom) = 2 ∧
      (show ℚ from (weighted.leftUnit (a := Two.a) (b := Two.b) (c := Two.a) ⟨⟩ ⟨⟩).hom) = 1 ∧
      (show ℚ from (weighted.rightUnit (a := Two.a) (b := Two.b) (c := Two.a) ⟨⟩ ⟨⟩).hom) = 2 :=
  ⟨rfl, rfl, rfl⟩

end Examples

section NonExamples

/-- On the data of `T_D̂`, the family of pentagonator cells with the weight of the third
object as component is a modification and fails the axiom on composites of five. -/
theorem not_associahedron_bad :
    ¬ Associahedron (comp := (twoScalTricategoryData ℚ).comp)
      (associator := (twoScalTricategoryData ℚ).associator) badPentagonator.app :=
  TricategoryGrayRouteModels.pentagonator_sep_associahedron_rejects

/-- On the data of `T_D̂`, the identity unit cells fail the unit axioms against the weighted
pentagonator. -/
theorem not_unitPrisms_identity :
    ¬ UnitPrisms (comp := (twoScalTricategoryData ℚ).comp)
      (id := fun x => Pseudofunctor.constPt ((twoScalTricategoryData ℚ).id x))
      (associator := (twoScalTricategoryData ℚ).associator)
      (leftUnitor := (twoScalTricategoryData ℚ).leftUnitorPt)
      (rightUnitor := (twoScalTricategoryData ℚ).rightUnitorPt)
      twistPentagonator.app twoUnitors.middleApp twoUnitors.leftApp twoUnitors.rightApp :=
  fun h => TricategoryGrayRouteModels.twoUnitors_sep_unitPrism₂_rejects h.1

/-- Unit cells on the data of `T_D̂`: the weighted middle and right cells with identity left
cells. -/
def leftIdentityUnitors : (twoScalTricategoryData ℚ).TwoUnitors :=
  { twistTwoUnitors with
    leftApp := twoUnitors.leftApp
    left_naturality := twoUnitors.left_naturality }

/-- Unit cells on the data of `T_D̂`: the weighted middle and left cells with identity right
cells. -/
def rightIdentityUnitors : (twoScalTricategoryData ℚ).TwoUnitors :=
  { twistTwoUnitors with
    rightApp := twoUnitors.rightApp
    right_naturality := twoUnitors.right_naturality }

open CategoryTheory.GrayCategory.Sanity TricategoryGrayRouteModels in
/-- With identity left cells the first unit prism fails against the weighted pentagonator: at
`a ⟶ b ⟶ b ⟶ b` its two sides are `4` and `2`. -/
theorem not_unitPrism₂_leftIdentity : ¬ leftIdentityUnitors.UnitPrism₂ twistPentagonator := by
  intro h
  have h' := h (a := Two.a) (b := Two.b) (c := Two.b) (d := Two.b) ⟨⟩ ⟨⟩ ⟨⟩
  try simp only [twoScalTricategoryData, twistPentagonator, twoUnitors, twoScalTwoUnitors,
    twistTwoUnitors, leftIdentityUnitors] at h'
  simp [TricategoryData.compHom, TricategoryData.compHomIso, TricategoryData.compIdIso,
    TricategoryData.compTensorator,
    TricategoryData.assocNat, bicategoricalComp, scal_comp_eq', scal_id_eq',
    scal_whiskerLeft, scal_whiskerRight, scal_associator_hom,
    scal_leftUnitor_hom, scal_rightUnitor_hom, scal_associator_inv, scal_leftUnitor_inv,
    scal_rightUnitor_inv, scalMul_map₂, scalMul_mapId_hom, scalMul_mapComp_hom,
    scalMul_mapComp_inv, scalIso_inv,
    equivOfEq_naturality_hom, equivOfEq_naturality_inv, scalUnit_hom] at h'
  replace h' : ((_ : ℚ) = _) := h'
  have e : wt Two.b * wt Two.b = wt Two.b := Eq.trans (by ring1) (h'.trans (by ring1))
  norm_num [wt] at e

open CategoryTheory.GrayCategory.Sanity TricategoryGrayRouteModels in
/-- With identity right cells the second unit prism fails against the weighted pentagonator:
at `a ⟶ b ⟶ b ⟶ b` its two sides are `1` and `1/2`. -/
theorem not_unitPrism₃_rightIdentity :
    ¬ rightIdentityUnitors.UnitPrism₃ twistPentagonator := by
  intro h
  have h' := h (a := Two.a) (b := Two.b) (c := Two.b) (d := Two.b) ⟨⟩ ⟨⟩ ⟨⟩
  try simp only [twoScalTricategoryData, twistPentagonator, twoUnitors, twoScalTwoUnitors,
    twistTwoUnitors, rightIdentityUnitors] at h'
  simp [TricategoryData.compHom, TricategoryData.compHomIso, TricategoryData.compIdIso,
    TricategoryData.compTensorator,
    TricategoryData.assocNat, bicategoricalComp, scal_comp_eq', scal_id_eq',
    scal_whiskerLeft, scal_whiskerRight, scal_associator_hom,
    scal_leftUnitor_hom, scal_rightUnitor_hom, scal_associator_inv, scal_leftUnitor_inv,
    scal_rightUnitor_inv, scalMul_map₂, scalMul_mapComp_hom,
    scalMul_mapId_inv, scalMul_mapComp_inv, scalIso_hom,
    equivOfEq_naturality_hom, equivOfEq_naturality_inv, scalUnit_hom, scalUnit_inv] at h'
  replace h' : ((_ : ℚ) = _) := h'
  have e : wtInv Two.b * wt Two.b = wtInv Two.b := Eq.trans (by ring1) (h'.trans (by ring1))
  norm_num [wt, wtInv] at e

/-- On the data of `T_D̂` with the weighted pentagonator and the weighted middle and right unit
cells, identity left unit cells fail the unit axioms: the first of them needs the left cells. -/
theorem not_unitPrisms_leftIdentity :
    ¬ UnitPrisms (comp := (twoScalTricategoryData ℚ).comp)
      (id := fun x => Pseudofunctor.constPt ((twoScalTricategoryData ℚ).id x))
      (associator := (twoScalTricategoryData ℚ).associator)
      (leftUnitor := (twoScalTricategoryData ℚ).leftUnitorPt)
      (rightUnitor := (twoScalTricategoryData ℚ).rightUnitorPt)
      twistPentagonator.app twistTwoUnitors.middleApp twoUnitors.leftApp
      twistTwoUnitors.rightApp :=
  fun h => not_unitPrism₂_leftIdentity h.1

/-- On the data of `T_D̂` with the weighted pentagonator and the weighted middle and left unit
cells, identity right unit cells fail the unit axioms: the second of them needs the right
cells. -/
theorem not_unitPrisms_rightIdentity :
    ¬ UnitPrisms (comp := (twoScalTricategoryData ℚ).comp)
      (id := fun x => Pseudofunctor.constPt ((twoScalTricategoryData ℚ).id x))
      (associator := (twoScalTricategoryData ℚ).associator)
      (leftUnitor := (twoScalTricategoryData ℚ).leftUnitorPt)
      (rightUnitor := (twoScalTricategoryData ℚ).rightUnitorPt)
      twistPentagonator.app twistTwoUnitors.middleApp twistTwoUnitors.leftApp
      twoUnitors.rightApp :=
  fun h => not_unitPrism₃_rightIdentity h.2

/-- On the data of `T_D̂` the weighted pentagonator and unit cells satisfy the unit axioms. -/
theorem unitPrisms_weighted :
    UnitPrisms (comp := (twoScalTricategoryData ℚ).comp)
      (id := fun x => Pseudofunctor.constPt ((twoScalTricategoryData ℚ).id x))
      (associator := (twoScalTricategoryData ℚ).associator)
      (leftUnitor := (twoScalTricategoryData ℚ).leftUnitorPt)
      (rightUnitor := (twoScalTricategoryData ℚ).rightUnitorPt)
      twistPentagonator.app twistTwoUnitors.middleApp twistTwoUnitors.leftApp
      twistTwoUnitors.rightApp :=
  weighted.unitPrisms

/-- On the data of `T_D̂` the weighted pentagonator satisfies the axiom on composites of
five. -/
theorem associahedron_weighted :
    Associahedron (comp := (twoScalTricategoryData ℚ).comp)
      (associator := (twoScalTricategoryData ℚ).associator) twistPentagonator.app :=
  weighted.associahedron

end NonExamples

section DoubleDeloop

/-- Over `B²ℤ` with one object and the tensor homomorphism `tensor c φ` as composition, the
constant family `p` of pentagonator cells satisfies the axiom on composites of five exactly
when `p - φ p = 2 (φ c - c)`. -/
theorem associahedron_doubleDeloop_iff (c : ℤ) (φ : ℤ →+ ℤ) (hφ : ∀ a, φ (φ a) = φ a)
    (e p : ℤ) :
    Associahedron (Obj := Unit) (Hom := fun _ _ => DoubleDeloop ℤ)
        (comp := fun _ _ _ => DoubleDeloop.tensor c φ)
        (associator := fun _ _ _ _ => (DoubleDeloop.tensorAssociator c φ hφ e).associator)
        (fun _ _ _ _ => DoubleDeloop.isoOf p) ↔
      p - φ p = (φ c - c) + (φ c - c) :=
  ⟨fun h => (DoubleDeloop.associahedron_iff c φ hφ e p).1 fun A B C D E =>
      @h () () () () () () A B C D E,
    fun h {_ _ _ _ _ _} A B C D E => (DoubleDeloop.associahedron_iff c φ hφ e p).2 h A B C D E⟩

/-- Over `B²ℤ` with one object and the tensor homomorphism `tensor c id` as composition, the
constant pentagonator cells `p` and unit cells `μ = m`, `λ = l`, `ρ = r` satisfy the two unit
axioms exactly when `p + 3c = l` and `p + c = r`. -/
theorem unitPrisms_doubleDeloop_iff (c e eₗ eᵣ p m l r : ℤ) :
    UnitPrisms (comp := (DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).comp)
        (id := fun a =>
          Pseudofunctor.constPt ((DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).id a))
        (associator := (DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).associator)
        (leftUnitor := (DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).leftUnitorPt)
        (rightUnitor := (DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).rightUnitorPt)
        (fun _ _ _ _ => DoubleDeloop.isoOf p) (fun _ _ => DoubleDeloop.isoOf m)
        (fun _ _ => DoubleDeloop.isoOf l) (fun _ _ => DoubleDeloop.isoOf r) ↔
      p + (c + c + c) = l ∧ p + c = r :=
  and_congr
    ⟨fun h => (DoubleDeloop.unitPrism₂_iff c e eₗ eᵣ l m r p).1 fun A C D =>
        @h () () () () A C D,
      fun h {_ _ _ _} A C D => (DoubleDeloop.unitPrism₂_iff c e eₗ eᵣ l m r p).2 h A C D⟩
    ⟨fun h => (DoubleDeloop.unitPrism₃_iff c e eₗ eᵣ l m r p).1 fun A A' D =>
        @h () () () () A A' D,
      fun h {_ _ _ _} A A' D => (DoubleDeloop.unitPrism₃_iff c e eₗ eᵣ l m r p).2 h A A' D⟩

/-- The monoidal bicategory `B²ℤ` with tensor `tensor c id`, whose interchange cells are `-c`,
as a tricategory with one object: its pentagonator is `p`, and its unit cells are `μ = m`,
`λ = p + 3c` and `ρ = p + c`. -/
def doubleDeloop (c e eₗ eᵣ p m : ℤ) : AlgebraicTricategory.{0, 0, 0, 0} where
  Obj := Unit
  Hom _ _ := DoubleDeloop ℤ
  comp := (DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).comp
  id a := Pseudofunctor.constPt ((DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).id a)
  associator := (DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).associator
  leftUnitor := (DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).leftUnitorPt
  rightUnitor := (DoubleDeloop.tricategoryData Unit c e eₗ eᵣ).rightUnitorPt
  pentagonator _ _ _ _ := DoubleDeloop.isoOf p
  pentagonator_naturality f g h k :=
    (DoubleDeloop.pentagonator c (AddMonoidHom.id ℤ) (fun _ => rfl) e p).naturality f g h k
  middleUnit _ _ := DoubleDeloop.isoOf m
  middleUnit_naturality f g :=
    (DoubleDeloop.twoUnitors c e eₗ eᵣ (p + (c + c + c)) m (p + c)).middle_naturality f g
  leftUnit _ _ := DoubleDeloop.isoOf (p + (c + c + c))
  leftUnit_naturality f g :=
    (DoubleDeloop.twoUnitors c e eₗ eᵣ (p + (c + c + c)) m (p + c)).left_naturality f g
  rightUnit _ _ := DoubleDeloop.isoOf (p + c)
  rightUnit_naturality f g :=
    (DoubleDeloop.twoUnitors c e eₗ eᵣ (p + (c + c + c)) m (p + c)).right_naturality f g
  associahedron A B C D E :=
    (DoubleDeloop.associahedron_iff c (AddMonoidHom.id ℤ) (fun _ => rfl) e p).2 (by simp)
      A B C D E
  unitPrisms :=
    ⟨fun A C D =>
        (DoubleDeloop.unitPrism₂_iff c e eₗ eᵣ (p + (c + c + c)) m (p + c) p).2 rfl A C D,
      fun A A' D =>
        (DoubleDeloop.unitPrism₃_iff c e eₗ eᵣ (p + (c + c + c)) m (p + c) p).2 rfl A A' D⟩

variable (c e eₗ eᵣ p m : ℤ) {x y z w v : (doubleDeloop c e eₗ eᵣ p m).Obj}

/-- The composition of `doubleDeloop` is not strict: its interchange 3-morphism is `-c`. -/
theorem doubleDeloop_compTensorator {f f' f'' : (doubleDeloop c e eₗ eᵣ p m).Hom x y}
    {g g' g'' : (doubleDeloop c e eₗ eᵣ p m).Hom y z} (s : f ⟶ f') (s' : f' ⟶ f'')
    (t : g ⟶ g') (t' : g' ⟶ g'') :
    DoubleDeloop.val ℤ (compTensorator (doubleDeloop c e eₗ eᵣ p m).comp s s' t t').hom = -c :=
  rfl

/-- The naturality squares of the unitors of `doubleDeloop` are the 3-morphism `-c`, and those
of its associator are `0`. -/
theorem doubleDeloop_naturality {f f' : (doubleDeloop c e eₗ eᵣ p m).Hom x y}
    {g g' : (doubleDeloop c e eₗ eᵣ p m).Hom y z} {h h' : (doubleDeloop c e eₗ eᵣ p m).Hom z w}
    (s : f ⟶ f') (t : g ⟶ g') (u : h ⟶ h') :
    DoubleDeloop.val ℤ (lNat (doubleDeloop c e eₗ eᵣ p m).leftUnitor s).hom = -c ∧
      DoubleDeloop.val ℤ (rNat (doubleDeloop c e eₗ eᵣ p m).rightUnitor s).hom = -c ∧
      DoubleDeloop.val ℤ (assocNat (doubleDeloop c e eₗ eᵣ p m).associator s t u).hom = 0 :=
  ⟨rfl, rfl, sub_self c⟩

/-- The pentagonator of `doubleDeloop` is `p`, and its unit cells `μ`, `λ`, `ρ` are `m`,
`p + 3c`, `p + c`. -/
theorem doubleDeloop_cells (A : (doubleDeloop c e eₗ eᵣ p m).Hom x y)
    (B : (doubleDeloop c e eₗ eᵣ p m).Hom y z) (C : (doubleDeloop c e eₗ eᵣ p m).Hom z w)
    (D : (doubleDeloop c e eₗ eᵣ p m).Hom w v) :
    DoubleDeloop.val ℤ ((doubleDeloop c e eₗ eᵣ p m).pentagonator A B C D).hom = p ∧
      DoubleDeloop.val ℤ ((doubleDeloop c e eₗ eᵣ p m).middleUnit A B).hom = m ∧
      DoubleDeloop.val ℤ ((doubleDeloop c e eₗ eᵣ p m).leftUnit A B).hom = p + (c + c + c) ∧
      DoubleDeloop.val ℤ ((doubleDeloop c e eₗ eᵣ p m).rightUnit A B).hom = p + c :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The axiom on composites of five is asked of composites through different objects. Over
`B²ℤ` with two objects and composition `tensor 1 0`, the only constant family of pentagonator
cells satisfying the axiom is `-2`; the family equal to `-2` on composites that return to
their starting object and to `0` on the others fails it, at a composite of five that does not
return. -/
theorem not_associahedron_endpoints :
    ¬ Associahedron (Obj := Bool) (Hom := fun _ _ => DoubleDeloop ℤ)
      (comp := fun _ _ _ => DoubleDeloop.tensor (1 : ℤ) 0)
      (associator := fun _ _ _ _ =>
        (DoubleDeloop.tensorAssociator (1 : ℤ) 0 (fun _ => rfl) 0).associator)
      (fun {a _ _ _ e} _ _ _ _ => DoubleDeloop.isoOf (if a = e then -2 else 0)) :=
  fun h => absurd
    ((DoubleDeloop.associahedron_iff (1 : ℤ) 0 (fun _ => rfl) 0 0).1 fun A B C D E =>
      @h true true false false false false A B C D E)
    (by decide)

/-- The first unit axiom is asked of composites through different objects. Over `B²ℤ` with two
objects, composition `tensor 1 id`, pentagonator cells `0` and unit cells `μ = 0`, `ρ = 1`,
the left unit cells must be `3`; the family equal to `3` on composites that return to their
starting object and to `0` on the others fails the unit axioms. -/
theorem not_unitPrisms_left_endpoints :
    ¬ UnitPrisms (Obj := Bool) (Hom := fun _ _ => DoubleDeloop ℤ)
      (comp := (DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).comp)
      (id := fun a =>
        Pseudofunctor.constPt ((DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).id a))
      (associator := (DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).associator)
      (leftUnitor := (DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).leftUnitorPt)
      (rightUnitor := (DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).rightUnitorPt)
      (fun _ _ _ _ => DoubleDeloop.isoOf 0) (fun _ _ => DoubleDeloop.isoOf 0)
      (fun {a _ c} _ _ => DoubleDeloop.isoOf (if a = c then 3 else 0))
      (fun _ _ => DoubleDeloop.isoOf 1) :=
  fun h => absurd
    ((DoubleDeloop.unitPrism₂_iff (1 : ℤ) 0 0 0 0 0 1 0).1 fun A C D =>
      @h.1 true true true false A C D)
    (by decide)

/-- The second unit axiom is asked of composites through different objects. Over `B²ℤ` with
two objects, composition `tensor 1 id`, pentagonator cells `0` and unit cells `μ = 0`,
`λ = 3`, the right unit cells must be `1`; the family equal to `1` on composites that return
to their starting object and to `0` on the others fails the unit axioms. -/
theorem not_unitPrisms_right_endpoints :
    ¬ UnitPrisms (Obj := Bool) (Hom := fun _ _ => DoubleDeloop ℤ)
      (comp := (DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).comp)
      (id := fun a =>
        Pseudofunctor.constPt ((DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).id a))
      (associator := (DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).associator)
      (leftUnitor := (DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).leftUnitorPt)
      (rightUnitor := (DoubleDeloop.tricategoryData Bool (1 : ℤ) 0 0 0).rightUnitorPt)
      (fun _ _ _ _ => DoubleDeloop.isoOf 0) (fun _ _ => DoubleDeloop.isoOf 0)
      (fun _ _ => DoubleDeloop.isoOf 3)
      (fun {a _ c} _ _ => DoubleDeloop.isoOf (if a = c then 1 else 0)) :=
  fun h => absurd
    ((DoubleDeloop.unitPrism₃_iff (1 : ℤ) 0 0 0 3 0 0 0).1 fun A A' D =>
      @h.2 true true false false A A' D)
    (by decide)

end DoubleDeloop

section Weights

/-- A function `ν` on the 3-morphisms of a tricategory, with values in an abelian group, is a
**weight** if it turns composites and the composition of the tricategory into sums, does not
change under whiskering, and vanishes on the constraints of the hom-bicategories and of the
composition pseudofunctors and on the naturality squares of the associator. -/
def IsWeight (T : AlgebraicTricategory.{w, v, u, u₀}) {M : Type*} [AddCommGroup M]
    (ν : ∀ {a b : T.Obj} {f g : T.Hom a b} {x y : f ⟶ g}, (x ⟶ y) → M) : Prop :=
  (∀ {a b : T.Obj} {f g : T.Hom a b} {x y z : f ⟶ g} (η : x ⟶ y) (θ : y ⟶ z),
      ν (η ≫ θ) = ν η + ν θ) ∧
    (∀ {a b : T.Obj} {f g h : T.Hom a b} (x : f ⟶ g) {y z : g ⟶ h} (η : y ⟶ z),
      ν (x ◁ η) = ν η) ∧
    (∀ {a b : T.Obj} {f g h : T.Hom a b} {x y : f ⟶ g} (η : x ⟶ y) (z : g ⟶ h),
      ν (η ▷ z) = ν η) ∧
    (∀ {a b : T.Obj} {f g h k : T.Hom a b} (x : f ⟶ g) (y : g ⟶ h) (z : h ⟶ k),
      ν (α_ x y z).hom = 0) ∧
    (∀ {a b : T.Obj} {f g : T.Hom a b} (x : f ⟶ g), ν (λ_ x).hom = 0 ∧ ν (ρ_ x).hom = 0) ∧
    (∀ {a b c : T.Obj} {f f' : T.Hom a b} {g g' : T.Hom b c} {x x' : f ⟶ f'} {y y' : g ⟶ g'}
      (i : x ≅ x') (j : y ≅ y'), ν (compHomIso T.comp i j).hom = ν i.hom + ν j.hom) ∧
    (∀ {a b c : T.Obj} (f : T.Hom a b) (g : T.Hom b c), ν (compIdIso T.comp f g).hom = 0) ∧
    (∀ {a b c : T.Obj} {f f' f'' : T.Hom a b} {g g' g'' : T.Hom b c} (x : f ⟶ f')
      (x' : f' ⟶ f'') (y : g ⟶ g') (y' : g' ⟶ g''), ν (compTensorator T.comp x x' y y').hom = 0) ∧
    ∀ {a b c d : T.Obj} {f f' : T.Hom a b} {g g' : T.Hom b c} {h h' : T.Hom c d}
      (x : f ⟶ f') (y : g ⟶ g') (z : h ⟶ h'), ν (assocNat T.associator x y z).hom = 0

/-- Over `B²ℤ` with the strict composition `tensor 0 id`, the 3-morphisms, which are integers, are
their own weights. -/
theorem isWeight_val (e eₗ eᵣ p m : ℤ) :
    IsWeight (doubleDeloop 0 e eₗ eᵣ p m) fun {_ _ _ _ _ _} η => DoubleDeloop.val ℤ η :=
  ⟨fun _ _ => rfl, fun {_ _ _ _ _} _ {_ _} _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

variable {T : AlgebraicTricategory.{w, v, u, u₀}} {M : Type*} [AddCommGroup M]
  {ν : ∀ {a b : T.Obj} {f g : T.Hom a b} {x y : f ⟶ g}, (x ⟶ y) → M} {a b c d e o : T.Obj}

/-- A weight vanishes on identities. -/
theorem IsWeight.id (h : IsWeight T ν) {f g : T.Hom a b} (x : f ⟶ g) : ν (𝟙 x) = 0 := by
  have := h.1 (𝟙 x) (𝟙 x)
  rwa [Category.comp_id, left_eq_add] at this

/-- A weight takes opposite values at an invertible 3-morphism and its inverse. -/
theorem IsWeight.inv (h : IsWeight T ν) {f g : T.Hom a b} {x y : f ⟶ g} (i : x ≅ y) :
    ν i.inv = -ν i.hom := by
  rw [eq_neg_iff_add_eq_zero, ← h.1, i.inv_hom_id]
  exact h.id y

/-- The weight of a pentagonator cell does not change along 2-morphisms. -/
theorem weight_pentagonator_eq (h : IsWeight T ν) {A A' : T.Hom a b} {B B' : T.Hom b c}
    {C C' : T.Hom c d} {D D' : T.Hom d e} (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C') (l : D ⟶ D') :
    ν (T.pentagonator A' B' C' D').hom = ν (T.pentagonator A B C D).hom := by
  have h' := congrArg ν (T.pentagonator_naturality f g k l)
  have hid {a b} {f g : T.Hom a b} (x : f ⟶ g) := h.id x
  have hinv {a b} {f g : T.Hom a b} {x y : f ⟶ g} (i : x ≅ y) := h.inv i
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  simpa [AlgebraicTricategory.pasteNat, AlgebraicTricategory.idNat, compNat, hid, hinv, h₁, h₂, h₃,
    h₄, h₅, h₆, h₇, h₈, h₉] using h'

/-- The weights of the pentagonator cells form a 4-cocycle. -/
theorem weight_pentagonator_cocycle (h : IsWeight T ν) (A : T.Hom a b) (B : T.Hom b c)
    (C : T.Hom c d) (D : T.Hom d e) (E : T.Hom e o) :
    ν (T.pentagonator A B C D).hom + (ν (T.pentagonator A B (compObj T.comp C D) E).hom +
        ν (T.pentagonator (compObj T.comp A B) C D E).hom) =
      ν (T.pentagonator B C D E).hom + (ν (T.pentagonator A (compObj T.comp B C) D E).hom +
        ν (T.pentagonator A B C (compObj T.comp D E)).hom) := by
  have h' := congrArg ν (T.associahedron A B C D E)
  have hid {a b} {f g : T.Hom a b} (x : f ⟶ g) := h.id x
  have hinv {a b} {f g : T.Hom a b} {x y : f ⟶ g} (i : x ≅ y) := h.inv i
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  simpa [bicategoricalComp, compIso3, hid, hinv, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉] using h'

/-- The weights of the pentagonator cells and of the middle unit cells give those of the left unit
cells. -/
theorem weight_leftUnit (h : IsWeight T ν) (A : T.Hom a b) (B : T.Hom b c) (C : T.Hom c d) :
    ν (T.leftUnit B C).hom = ν (T.pentagonator A (idObj T.id b) B C).hom +
      ν (T.middleUnit A (compObj T.comp B C)).hom - ν (T.middleUnit A B).hom := by
  have h' := congrArg ν (T.unitPrisms.1 A B C)
  have hid {a b} {f g : T.Hom a b} (x : f ⟶ g) := h.id x
  have hinv {a b} {f g : T.Hom a b} {x y : f ⟶ g} (i : x ≅ y) := h.inv i
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  simp [bicategoricalComp, hid, hinv, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉] at h'
  rw [← h']
  abel

/-- The weights of the pentagonator cells and of the middle unit cells give those of the right unit
cells. -/
theorem weight_rightUnit (h : IsWeight T ν) (A : T.Hom a b) (B : T.Hom b c) (C : T.Hom c d) :
    ν (T.rightUnit A B).hom = ν (T.pentagonator A B (idObj T.id c) C).hom +
      ν (T.middleUnit (compObj T.comp A B) C).hom - ν (T.middleUnit B C).hom := by
  have h' := congrArg ν (T.unitPrisms.2 A B C)
  have hid {a b} {f g : T.Hom a b} (x : f ⟶ g) := h.id x
  have hinv {a b} {f g : T.Hom a b} {x y : f ⟶ g} (i : x ≅ y) := h.inv i
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  simp [bicategoricalComp, hid, hinv, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉] at h'
  rw [← sub_eq_add_neg, eq_sub_iff_add_eq] at h'
  rw [← h']
  abel

end Weights

end CategoryTheory.AlgebraicTricategorySanity
