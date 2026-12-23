/-
The free symmetric monoidal bicategory on a 2-globular set is left adjoint to the forgetful functor.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Globular
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Unique

/-!
# The free symmetric monoidal bicategory on a 2-globular set

* `ComplementaryLemmas.CellTypes.Map.toGlobularMap`: the map from a 2-globular set to the cells of a
  symmetric monoidal bicategory that has given values.
* `ComplementaryLemmas.CellTypes.generating`: each cell as a generating cell of the free symmetric monoidal
  bicategory.
* `ComplementaryLemmas.StrictSymBicat.free`, `ComplementaryLemmas.StrictSymBicat.adjunction`: the left adjoint of
  the forgetful functor from symmetric monoidal bicategories and strict homomorphisms.
-/

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

/-- The face maps between globes. -/
abbrev face₂₀ (s : Bool) : globe₂ ⟶ globe₀ := Quiver.Hom.op (.face Nat.zero_lt_two s)

namespace CellTypes

variable {Q : GlobularSet 2}

theorem map_face₁₀ (s t : Bool) (y : Q.obj globe₂) :
    Q.map (face₁₀ s) (Q.map (face₂₁ t) y) = Q.map (face₂₀ s) y :=
  (Functor.map_comp_apply Q (face₂₁ t) (face₁₀ s) y).symm

/-- A cell of dimension 1, with its boundary. -/
def edge (x : Q.obj globe₁) :
    (ofGlobular Q).Hom (Q.map (face₁₀ false) x) (Q.map (face₁₀ true) x) :=
  ⟨x, rfl, rfl⟩

/-- The source and the target of a cell of dimension 2, with their common boundary. -/
def side (y : Q.obj globe₂) (s : Bool) :
    (ofGlobular Q).Hom (Q.map (face₂₀ false) y) (Q.map (face₂₀ true) y) :=
  ⟨Q.map (face₂₁ s) y, map_face₁₀ _ _ y, map_face₁₀ _ _ y⟩

/-- A cell of dimension 2, with its boundary. -/
def disc (y : Q.obj globe₂) : (ofGlobular Q).Hom₂ (side y false) (side y true) :=
  ⟨y, rfl, rfl⟩

namespace Map

variable {N : SymmetricMonoidalBicat.{0, 0, 0}} (φ : (ofGlobular Q).Map (.ofBicat N))

/-- The value of a cell of dimension 1 does not depend on the names of its source and target. -/
theorem cell₁_edge {a b : Q.obj globe₀} (f : (ofGlobular Q).Hom a b) :
    cell₁ (φ.val₁ (.of (edge f.1))) = cell₁ (φ.val₁ (.of f)) := by
  obtain ⟨x, rfl, rfl⟩ := f
  rfl

/-- The value of a cell of dimension 2 does not depend on the names of its source and target. -/
theorem cell₂_disc {a b : Q.obj globe₀} {f g : (ofGlobular Q).Hom a b}
    (η : (ofGlobular Q).Hom₂ f g) :
    cell₂ (φ.val₂ (.of (disc η.1))) = cell₂ (φ.val₂ (.of η)) := by
  obtain ⟨x, ha, hb⟩ := f
  obtain ⟨x', ha', hb'⟩ := g
  obtain ⟨y, hf, hg⟩ := η
  obtain rfl : _ = x := hf
  obtain rfl : _ = x' := hg
  obtain rfl : _ = a := (map_face₁₀ _ _ y).symm.trans ha
  obtain rfl : _ = b := (map_face₁₀ _ _ y).symm.trans hb
  rfl

/-- The value of a cell of any dimension. -/
noncomputable def cellMap : (k : ℕ) → (hk : k ≤ 2) → Q.obj (op ⟨k, hk⟩) → GlobularCells N.carrier k
  | 0, _, a => φ.val₀ (.of a)
  | 1, _, x => cell₁ (φ.val₁ (.of (edge x)))
  | 2, _, y => cell₂ (φ.val₂ (.of (disc y)))

/-- The map from a 2-globular set to the cells of a symmetric monoidal bicategory that has given
values. -/
noncomputable def toGlobularMap : Q ⟶ toGlobularSet N.carrier where
  app j := TypeCat.ofHom (φ.cellMap j.unop.dim j.unop.le)
  naturality {j k} f := by
    obtain ⟨⟨a, ha⟩⟩ := j; obtain ⟨⟨b, hb⟩⟩ := k; obtain ⟨f⟩ := f
    ext x
    cases f with
    | id => exact congrArg (φ.cellMap a ha) (Functor.map_id_apply Q _ x)
    | face lt s =>
      dsimp only at lt
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by omega
      · cases s <;> rfl
      · cases s <;> rfl
      · cases s
        · exact φ.cell₁_edge (side x false)
        · exact φ.cell₁_edge (side x true)

theorem cell₁_ofGlobularMap (m : Q ⟶ toGlobularSet N.carrier) {a b : Q.obj globe₀}
    (f : (ofGlobular Q).Hom a b) :
    cell₁ ((ofGlobularMap m).val₁ (.of f)) = app₁ m f.1 :=
  cell₁_homOfCell _ ((source_app₁ m f.1).trans (congrArg (app₀ m) f.2.1))
    ((target_app₁ m f.1).trans (congrArg (app₀ m) f.2.2))

theorem cell₂_ofGlobularMap (m : Q ⟶ toGlobularSet N.carrier) {a b : Q.obj globe₀}
    {f g : (ofGlobular Q).Hom a b} (η : (ofGlobular Q).Hom₂ f g) :
    cell₂ ((ofGlobularMap m).val₂ (.of η)) = app₂ m η.1 :=
  cell₂_hom₂OfCell _
    ((source_app₂ m η.1).trans ((congrArg (app₁ m) η.2.1).trans (cell₁_ofGlobularMap m f).symm))
    ((target_app₂ m η.1).trans ((congrArg (app₁ m) η.2.2).trans (cell₁_ofGlobularMap m g).symm))

@[simp]
theorem toGlobularMap_ofGlobularMap (m : Q ⟶ toGlobularSet N.carrier) :
    (ofGlobularMap m).toGlobularMap = m := by
  ext ⟨⟨k, hk⟩⟩ x
  match k with
  | 0 => rfl
  | 1 => exact cell₁_ofGlobularMap m (edge x)
  | 2 => exact cell₂_ofGlobularMap m (disc x)

end Map

variable (Q) in
/-- Each cell as a generating cell of the free symmetric monoidal bicategory. -/
def generating : (ofGlobular Q).Map (.ofBicat (ofGlobular Q).free) where
  obj a := free₀ (X := ofGlobular Q) (.of a)
  map f := free₁ (.of f)
  map₂ η := free₂ (.of η)

variable {N : SymmetricMonoidalBicat.{0, 0, 0}}

/-- The strict homomorphism given by a map of 2-globular sets extends it. -/
theorem generating_comp_toStrict (m : Q ⟶ toGlobularSet N.carrier) :
    (generating Q).toGlobularMap ≫
      toGlobularSetMap (Map.ofGlobularMap m).toStrict.toPseudofunctor = m := by
  refine Eq.trans ?_ (Map.toGlobularMap_ofGlobularMap m)
  ext ⟨⟨k, hk⟩⟩ x
  match k with
  | 0 | 1 | 2 => rfl

/-- A strict homomorphism extends the map that it induces on the generating cells. -/
theorem isExtension_generating {F : StrictPseudofunctor (ofGlobular Q).free.carrier N.carrier}
    (hF : KeepsOperations (M := (ofGlobular Q).free) F) :
    (Map.ofGlobularMap ((generating Q).toGlobularMap ≫
      toGlobularSetMap F.toPseudofunctor)).IsExtension F where
  keepsOperations := hF
  obj _ := rfl
  map f := (cell₁_map F.toPseudofunctor ((generating Q).cell₁_edge f)).symm.trans
    (Map.cell₁_ofGlobularMap ((generating Q).toGlobularMap ≫
      toGlobularSetMap F.toPseudofunctor) f).symm
  map₂ η := (cell₂_map₂ F.toPseudofunctor ((generating Q).cell₂_disc η)).symm.trans
    (Map.cell₂_ofGlobularMap ((generating Q).toGlobularMap ≫
      toGlobularSetMap F.toPseudofunctor) η).symm

/-- A strict homomorphism from the free symmetric monoidal bicategory is determined by the map that
it induces on the generating cells. -/
theorem toStrict_generating_comp
    {F : StrictPseudofunctor (ofGlobular Q).free.carrier N.carrier}
    (hF : KeepsOperations (M := (ofGlobular Q).free) F) :
    toGlobularSetMap (Map.ofGlobularMap ((generating Q).toGlobularMap ≫
      toGlobularSetMap F.toPseudofunctor)).toStrict.toPseudofunctor =
      toGlobularSetMap F.toPseudofunctor := by
  have h := isExtension_generating hF
  ext ⟨⟨k, hk⟩⟩ x
  match k with
  | 0 => exact (h.obj_eq x).symm
  | 1 => exact (h.map_eq x.2.2).symm
  | _ + 2 => exact (h.map₂_eq x.2.2.2.2).symm

end CellTypes

namespace StrictSymBicat

open CellTypes

/-- Maps from a 2-globular set to the cells of a symmetric monoidal bicategory are the same as
strict homomorphisms from the free symmetric monoidal bicategory on it. -/
noncomputable def homEquiv (Q : GlobularSet 2) (N : StrictSymBicat) :
    ((⟨(ofGlobular Q).free⟩ : StrictSymBicat) ⟶ N) ≃ (Q ⟶ forget.obj N) where
  toFun φ := (generating Q).toGlobularMap ≫ forget.map φ
  invFun m := ⟨toGlobularSetMap (Map.ofGlobularMap m).toStrict.toPseudofunctor, _,
    (Map.ofGlobularMap m).keepsOperations_toStrict, rfl⟩
  left_inv φ := by
    obtain ⟨_, F, hF, rfl⟩ := φ
    exact Hom.ext (toStrict_generating_comp hF)
  right_inv m := generating_comp_toStrict m

theorem homEquiv_comp (Q : GlobularSet 2) (N N' : StrictSymBicat) (ψ : N ⟶ N')
    (φ : (⟨(ofGlobular Q).free⟩ : StrictSymBicat) ⟶ N) :
    homEquiv Q N' (φ ≫ ψ) = homEquiv Q N φ ≫ forget.map ψ :=
  (Category.assoc (generating Q).toGlobularMap (forget.map φ) (forget.map ψ)).symm

/-- The free symmetric monoidal bicategory on a 2-globular set. -/
noncomputable def free : GlobularSet 2 ⥤ StrictSymBicat :=
  Adjunction.leftAdjointOfEquiv homEquiv homEquiv_comp

/-- **The forgetful functor from symmetric monoidal bicategories and strict homomorphisms to
2-globular sets has a left adjoint.** -/
noncomputable def adjunction : free ⊣ forget :=
  Adjunction.adjunctionOfEquivLeft homEquiv homEquiv_comp

instance : forget.IsRightAdjoint := adjunction.isRightAdjoint

end StrictSymBicat

end ComplementaryLemmas
