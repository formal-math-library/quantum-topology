/-
The symmetric monoidal category of bordisms with p₁-structure.
-/
import Canon.Bordism.P1.Cylinder
import Canon.Lemmas.Bordism.P1.Coherence
import Canon.Lemmas.Bordism.P1.CylinderSum
import Canon.Lemmas.Bordism.P1.CylinderUnit
import Canon.Lemmas.Bordism.P1.GluingAssoc

/-!
# The `p₁`-structure bordism category

The closed oriented surfaces with `p₁`-structure are the objects of a category whose morphisms are
the classes of bordisms with `p₁`-structure.  Morphisms are composed by gluing, and the identity of
a surface is the class of the product cylinder.  Disjoint union makes the category symmetric
monoidal; the associativity, unit and symmetry isomorphisms are the classes of the mapping cylinders
of the canonical diffeomorphisms.

## Main definitions

* `BordismB.P1CobordismClass.comp f g`: the composite of two classes.
* `BordismB.P1Surface.category`: the category.
* `BordismB.P1Surface.Diffeo M N`: the diffeomorphisms that carry the `p₁`-structures.
* `BordismB.P1CobordismClass.ofDiffeo e`: the class of the mapping cylinder of `e`.
* `BordismB.P1CobordismClass.tensor f g`: the disjoint union of two classes.
* `BordismB.P1Surface.monoidalCategory`, `BordismB.P1Surface.symmetricCategory`: the symmetric
  monoidal structure.
-/

open CategoryTheory Manifold
open scoped ContDiff

noncomputable section

namespace BordismB

variable {M N P M' N' P' M'' N'' : P1Surface}

/-! ### The category -/

namespace P1CobordismClass

/-- The class of a bordism with `p₁`-structure. -/
def mk (W : P1Cobordism M N) : P1CobordismClass M N :=
  Quot.mk _ W

/-- Every class is the class of a bordism. -/
theorem exists_rep (f : P1CobordismClass M N) : ∃ W, mk W = f :=
  Quot.exists_rep f

/-- Two bordisms have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff {W W' : P1Cobordism M N} : mk W = mk W' ↔ W.Equiv W' := by
  refine Quot.eq.trans ?_
  rw [(P1Cobordism.equiv_equivalence M N).eqvGen_iff]

/-- The class `h` is a composite of the classes `f` and `g`: some bordism in `h` is a gluing of a
bordism in `f` and a bordism in `g`. -/
def IsComp (f : P1CobordismClass M N) (g : P1CobordismClass N P) (h : P1CobordismClass M P) :
    Prop :=
  ∃ (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) (X : P1Cobordism M P)
    (j₁ : W₁.bordism.carrier → X.bordism.carrier) (j₂ : W₂.bordism.carrier → X.bordism.carrier),
    mk W₁ = f ∧ mk W₂ = g ∧ mk X = h ∧ W₁.IsGluing W₂ X j₁ j₂

/-- Two composable classes have exactly one composite. -/
theorem existsUnique_isComp (f : P1CobordismClass M N) (g : P1CobordismClass N P) :
    ∃! h : P1CobordismClass M P, IsComp f g h := by
  obtain ⟨W₁, rfl⟩ := exists_rep f
  obtain ⟨W₂, rfl⟩ := exists_rep g
  obtain ⟨β, h₁, h₂, h⟩ := P1Cobordism.exists_isGluing W₁ W₂ (isGluing_glue W₁.bordism W₂.bordism)
  refine ⟨mk ⟨glue W₁.bordism W₂.bordism, β, h₁, h₂⟩, ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨W₁', W₂', X, j₁, j₂, e₁, e₂, rfl, hX⟩
  exact mk_eq_mk_iff.2 (hX.equiv_of_equiv h (mk_eq_mk_iff.1 e₁) (mk_eq_mk_iff.1 e₂))

/-- The composite of two classes: the class of the gluings of a bordism in `f` and a bordism in
`g`. -/
def comp (f : P1CobordismClass M N) (g : P1CobordismClass N P) : P1CobordismClass M P :=
  (existsUnique_isComp f g).choose

/-- The composite of the classes of two bordisms is the class of any gluing of them. -/
theorem mk_comp_mk {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P}
    {j₁ : W₁.bordism.carrier → X.bordism.carrier} {j₂ : W₂.bordism.carrier → X.bordism.carrier}
    (h : W₁.IsGluing W₂ X j₁ j₂) : (mk W₁).comp (mk W₂) = mk X :=
  ((existsUnique_isComp (mk W₁) (mk W₂)).choose_spec.2 _
    ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, h⟩).symm

/-- Two bordisms with `p₁`-structure have a gluing. -/
theorem exists_isGluing (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) :
    ∃ (X : P1Cobordism M P) (j₁ : W₁.bordism.carrier → X.bordism.carrier)
      (j₂ : W₂.bordism.carrier → X.bordism.carrier), W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨β, h₁, h₂, h⟩ := P1Cobordism.exists_isGluing W₁ W₂ (isGluing_glue W₁.bordism W₂.bordism)
  exact ⟨_, _, _, h⟩

/-- The composite of the classes of two bordisms is the class of `X` exactly when `X` is a gluing of
them. -/
theorem mk_comp_mk_eq_mk_iff {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P} :
    (mk W₁).comp (mk W₂) = mk X ↔ ∃ (j₁ : W₁.bordism.carrier → X.bordism.carrier)
      (j₂ : W₂.bordism.carrier → X.bordism.carrier), W₁.IsGluing W₂ X j₁ j₂ := by
  refine ⟨fun hX => ?_, fun ⟨_, _, h⟩ => mk_comp_mk h⟩
  obtain ⟨Y, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
  exact h.of_equiv (mk_eq_mk_iff.1 ((mk_comp_mk h).symm.trans hX))

end P1CobordismClass

/-- The category of bordisms with `p₁`-structure: its objects are the closed oriented surfaces with
a `p₁`-structure on the sum of a line and the tangent bundle, and its morphisms are the compact
oriented 3-dimensional bordisms with a `p₁`-structure that restricts to those of the ends, up to
diffeomorphism fixing the ends and homotopy of the structures relative to the boundary.
Composition is gluing, and the identity is the class of the product cylinder. -/
instance P1Surface.category : Category P1Surface where
  Hom := P1CobordismClass
  id M := P1CobordismClass.mk (P1Cobordism.cylinder M)
  comp := P1CobordismClass.comp
  id_comp f := by
    obtain ⟨W, rfl⟩ := P1CobordismClass.exists_rep f
    obtain ⟨j₁, j₂, h⟩ := P1Cobordism.exists_isGluing_cylinder_self W
    exact P1CobordismClass.mk_comp_mk h
  comp_id f := by
    obtain ⟨W, rfl⟩ := P1CobordismClass.exists_rep f
    obtain ⟨j₁, j₂, h⟩ := P1Cobordism.exists_isGluing_self_cylinder W
    exact P1CobordismClass.mk_comp_mk h
  assoc f g h := by
    obtain ⟨W₁, rfl⟩ := P1CobordismClass.exists_rep f
    obtain ⟨W₂, rfl⟩ := P1CobordismClass.exists_rep g
    obtain ⟨W₃, rfl⟩ := P1CobordismClass.exists_rep h
    obtain ⟨X₁₂, i₁, i₂, h₁₂⟩ := P1CobordismClass.exists_isGluing W₁ W₂
    obtain ⟨X₂₃, l₂, l₃, h₂₃⟩ := P1CobordismClass.exists_isGluing W₂ W₃
    obtain ⟨Z, k₁₂, k₃, hZ⟩ := P1CobordismClass.exists_isGluing X₁₂ W₃
    rw [P1CobordismClass.mk_comp_mk h₁₂, P1CobordismClass.mk_comp_mk h₂₃,
      P1CobordismClass.mk_comp_mk hZ, P1CobordismClass.mk_comp_mk (h₁₂.assoc h₂₃ hZ)]

/-! ### Disjoint unions -/

namespace P1Surface

/-- The diffeomorphisms of surfaces that carry the orientation and the `p₁`-structure. -/
def Diffeo (M N : P1Surface) : Type :=
  {f : M.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.manifold.carrier // M.Preserves N f}

namespace Diffeo

/-- Diffeomorphisms with the same values are equal. -/
theorem ext_apply {e e' : M.Diffeo N} (h : ∀ x, e.1 x = e'.1 x) : e = e' :=
  Subtype.ext (Diffeomorph.ext h)

/-- The identity. -/
def refl (M : P1Surface) : M.Diffeo M := ⟨_, Preserves.refl M⟩

/-- The inverse. -/
def symm (e : M.Diffeo N) : N.Diffeo M := ⟨_, e.2.symm⟩

/-- The composite. -/
def trans (e : M.Diffeo N) (e' : N.Diffeo P) : M.Diffeo P := ⟨_, e.2.trans e'.2⟩

/-- The disjoint union. -/
def sum (e : M.Diffeo N) (e' : M'.Diffeo N') : (M.sum M').Diffeo (N.sum N') :=
  ⟨_, preserves_sumCongr e.2 e'.2⟩

/-- The associativity of disjoint unions. -/
def sumAssoc (M M' M'' : P1Surface) : ((M.sum M').sum M'').Diffeo (M.sum (M'.sum M'')) :=
  ⟨_, preserves_sumAssoc M M' M''⟩

/-- The exchange of the parts of a disjoint union. -/
def sumComm (M M' : P1Surface) : (M.sum M').Diffeo (M'.sum M) := ⟨_, preserves_sumComm M M'⟩

/-- The left unit of disjoint unions. -/
def emptySum (M : P1Surface) : (empty.sum M).Diffeo M := ⟨_, preserves_emptySum M⟩

/-- The right unit of disjoint unions. -/
def sumEmpty (M : P1Surface) : (M.sum empty).Diffeo M := ⟨_, preserves_sumEmpty M⟩

end Diffeo

end P1Surface

namespace P1CobordismClass

open P1Surface

/-- The disjoint union of two classes of bordisms with `p₁`-structure. -/
def tensor (f : P1CobordismClass M N) (g : P1CobordismClass M' N') :
    P1CobordismClass (M.sum M') (N.sum N') :=
  Quot.map₂ P1Cobordism.sum (fun W _ _ h => (P1Cobordism.Equiv.refl W).sum h)
    (fun _ _ W h => h.sum (P1Cobordism.Equiv.refl W)) f g

/-- The class of the mapping cylinder of a diffeomorphism that carries the `p₁`-structures: the
product cylinder with its outgoing end read through the diffeomorphism. -/
def ofDiffeo (e : M.Diffeo N) : P1CobordismClass M N :=
  mk ((P1Cobordism.cylinder M).relabelOut e.1 e.2)

/-- Composing with the mapping cylinder of a diffeomorphism relabels the outgoing end. -/
theorem mk_comp_ofDiffeo (W : P1Cobordism M N) (e : N.Diffeo P) :
    (mk W).comp (ofDiffeo e) = mk (W.relabelOut e.1 e.2) := by
  obtain ⟨j₁, j₂, h⟩ := P1Cobordism.exists_isGluing_self_cylinder W
  exact mk_comp_mk (h.relabelOut e.1 e.2)

/-- Composing the mapping cylinder of a diffeomorphism with a bordism relabels the incoming end. -/
theorem ofDiffeo_comp_mk (W : P1Cobordism M N) (e : M'.Diffeo M) :
    (ofDiffeo e).comp (mk W) = mk (W.relabelIn e.1 e.2) := by
  obtain ⟨j₁, j₂, h⟩ :=
    P1Cobordism.exists_isGluing_cylinder_self (W.relabelIn e.1 e.2)
  exact mk_comp_mk ((P1Cobordism.IsGluing.relabelOut_left_iff e.1 e.2).2 h)

/-- Mapping cylinders compose as the diffeomorphisms do. -/
theorem ofDiffeo_comp_ofDiffeo (e : M.Diffeo N) (e' : N.Diffeo P) :
    (ofDiffeo e).comp (ofDiffeo e') = ofDiffeo (e.trans e') :=
  mk_comp_ofDiffeo _ e'

/-- The mapping cylinder of the identity is the product cylinder. -/
theorem ofDiffeo_refl (M : P1Surface) : ofDiffeo (.refl M) = 𝟙 M :=
  rfl

/-- The interchange law. -/
theorem tensor_comp_tensor (f : P1CobordismClass M N) (g : P1CobordismClass N P)
    (f' : P1CobordismClass M' N') (g' : P1CobordismClass N' P') :
    (f.tensor f').comp (g.tensor g') = (f.comp g).tensor (f'.comp g') := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₁', rfl⟩ := f'.exists_rep
  obtain ⟨W₂', rfl⟩ := g'.exists_rep
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
  obtain ⟨X', j₁', j₂', h'⟩ := exists_isGluing W₁' W₂'
  rw [mk_comp_mk h, mk_comp_mk h']
  exact mk_comp_mk (h.sum h')

/-- The disjoint union of two identities is the identity. -/
theorem id_tensor_id (M M' : P1Surface) : tensor (𝟙 M) (𝟙 M') = 𝟙 (M.sum M') :=
  mk_eq_mk_iff.2 (P1Cobordism.cylinder_sum_equiv M M')

/-- The disjoint union of mapping cylinders is the mapping cylinder of the disjoint union. -/
theorem ofDiffeo_tensor_ofDiffeo (e : M.Diffeo N) (e' : M'.Diffeo N') :
    (ofDiffeo e).tensor (ofDiffeo e') = ofDiffeo (e.sum e') :=
  mk_eq_mk_iff.2 ((P1Cobordism.relabelOut_sum_equiv _ _ _ e.2 _ e'.2).trans
    ((P1Cobordism.cylinder_sum_equiv M M').relabelOut _ _))

/-- If `W` relabelled on the outgoing side along `e'` is equivalent to `W'` relabelled on the
incoming side along `e`, then the square of the classes of `W`, `W'`, `e` and `e'` commutes. -/
theorem mk_comp_ofDiffeo_eq {W : P1Cobordism M N} {W' : P1Cobordism M' N'} {e : M.Diffeo M'}
    {e' : N.Diffeo N'} (h : (W.relabelOut e'.1 e'.2).Equiv
      (W'.relabelIn e.1 e.2)) :
    (mk W).comp (ofDiffeo e') = (ofDiffeo e).comp (mk W') := by
  rw [mk_comp_ofDiffeo, ofDiffeo_comp_mk]
  exact mk_eq_mk_iff.2 h

/-- The isomorphism given by a diffeomorphism that carries the `p₁`-structures. -/
def isoOfDiffeo (e : M.Diffeo N) : M ≅ N where
  hom := ofDiffeo e
  inv := ofDiffeo e.symm
  hom_inv_id := (ofDiffeo_comp_ofDiffeo e e.symm).trans
    (congrArg ofDiffeo (Diffeo.ext_apply (e' := .refl M) e.1.symm_apply_apply))
  inv_hom_id := (ofDiffeo_comp_ofDiffeo e.symm e).trans
    (congrArg ofDiffeo (Diffeo.ext_apply (e' := .refl N) e.1.apply_symm_apply))

/-- The pentagon identity. -/
theorem pentagon (W X Y Z : P1Surface) :
    ((ofDiffeo (.sumAssoc W X Y)).tensor (𝟙 Z)).comp ((ofDiffeo (.sumAssoc W (X.sum Y) Z)).comp
      (tensor (𝟙 W) (ofDiffeo (.sumAssoc X Y Z)))) =
      (ofDiffeo (.sumAssoc (W.sum X) Y Z)).comp (ofDiffeo (.sumAssoc W X (Y.sum Z))) := by
  rw [← ofDiffeo_refl Z, ← ofDiffeo_refl W, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  refine congrArg ofDiffeo (Diffeo.ext_apply ?_)
  rintro (((w | x) | y) | z) <;> rfl

/-- The triangle identity. -/
theorem triangle (X Y : P1Surface) :
    (ofDiffeo (.sumAssoc X empty Y)).comp (tensor (𝟙 X) (ofDiffeo (.emptySum Y))) =
      (ofDiffeo (.sumEmpty X)).tensor (𝟙 Y) := by
  rw [← ofDiffeo_refl X, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo]
  refine congrArg ofDiffeo (Diffeo.ext_apply ?_)
  rintro ((x | e) | y)
  · rfl
  · exact isEmptyElim (α := empty.manifold.carrier) e
  · rfl

/-- The first hexagon identity. -/
theorem hexagon_forward (X Y Z : P1Surface) :
    (ofDiffeo (.sumAssoc X Y Z)).comp ((ofDiffeo (.sumComm X (Y.sum Z))).comp
      (ofDiffeo (.sumAssoc Y Z X))) =
      ((ofDiffeo (.sumComm X Y)).tensor (𝟙 Z)).comp ((ofDiffeo (.sumAssoc Y X Z)).comp
        (tensor (𝟙 Y) (ofDiffeo (.sumComm X Z)))) := by
  rw [← ofDiffeo_refl Z, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  refine congrArg ofDiffeo (Diffeo.ext_apply ?_)
  rintro ((x | y) | z) <;> rfl

/-- The second hexagon identity. -/
theorem hexagon_reverse (X Y Z : P1Surface) :
    (ofDiffeo (Diffeo.sumAssoc X Y Z).symm).comp ((ofDiffeo (.sumComm (X.sum Y) Z)).comp
      (ofDiffeo (Diffeo.sumAssoc Z X Y).symm)) =
      (tensor (𝟙 X) (ofDiffeo (.sumComm Y Z))).comp ((ofDiffeo (Diffeo.sumAssoc X Z Y).symm).comp
        ((ofDiffeo (.sumComm X Z)).tensor (𝟙 Y))) := by
  rw [← ofDiffeo_refl X, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  refine congrArg ofDiffeo (Diffeo.ext_apply ?_)
  rintro (x | y | z) <;> rfl

/-- The symmetry is its own inverse. -/
theorem symmetry (X Y : P1Surface) :
    (ofDiffeo (.sumComm X Y)).comp (ofDiffeo (.sumComm Y X)) = 𝟙 (X.sum Y) := by
  rw [← ofDiffeo_refl, ofDiffeo_comp_ofDiffeo]
  refine congrArg ofDiffeo (Diffeo.ext_apply ?_)
  rintro (x | y) <;> rfl

/-- Naturality of the associativity. -/
theorem tensor_comp_sumAssoc (f : P1CobordismClass M N) (g : P1CobordismClass M' N')
    (h : P1CobordismClass M'' N'') :
    ((f.tensor g).tensor h).comp (ofDiffeo (.sumAssoc N N' N'')) =
      (ofDiffeo (.sumAssoc M M' M'')).comp (f.tensor (g.tensor h)) := by
  obtain ⟨W, rfl⟩ := exists_rep f
  obtain ⟨W', rfl⟩ := exists_rep g
  obtain ⟨W'', rfl⟩ := exists_rep h
  exact mk_comp_ofDiffeo_eq (e := .sumAssoc _ _ _) (e' := .sumAssoc _ _ _)
    (P1Cobordism.sum_assoc_equiv W W' W'')

/-- Naturality of the symmetry. -/
theorem tensor_comp_sumComm (f : P1CobordismClass M N) (g : P1CobordismClass M' N') :
    (f.tensor g).comp (ofDiffeo (.sumComm N N')) =
      (ofDiffeo (.sumComm M M')).comp (g.tensor f) := by
  obtain ⟨W, rfl⟩ := exists_rep f
  obtain ⟨W', rfl⟩ := exists_rep g
  exact mk_comp_ofDiffeo_eq (e := .sumComm _ _) (e' := .sumComm _ _)
    (P1Cobordism.sum_comm_equiv W W')

/-- Naturality of the left unit. -/
theorem tensor_comp_emptySum (f : P1CobordismClass M N) :
    (tensor (𝟙 empty) f).comp (ofDiffeo (.emptySum N)) = (ofDiffeo (.emptySum M)).comp f := by
  obtain ⟨W, rfl⟩ := exists_rep f
  have : IsEmpty (P1Cobordism.cylinder empty).bordism.carrier := isEmpty_cylinder_empty 2
  exact mk_comp_ofDiffeo_eq (e := .emptySum _) (e' := .emptySum _)
    (P1Cobordism.empty_sum_equiv W (P1Cobordism.cylinder empty))

/-- Naturality of the right unit. -/
theorem tensor_comp_sumEmpty (f : P1CobordismClass M N) :
    (f.tensor (𝟙 empty)).comp (ofDiffeo (.sumEmpty N)) = (ofDiffeo (.sumEmpty M)).comp f := by
  obtain ⟨W, rfl⟩ := exists_rep f
  have : IsEmpty (P1Cobordism.cylinder empty).bordism.carrier := isEmpty_cylinder_empty 2
  exact mk_comp_ofDiffeo_eq (e := .sumEmpty _) (e' := .sumEmpty _)
    (P1Cobordism.sum_empty_equiv W (P1Cobordism.cylinder empty))

end P1CobordismClass

namespace P1Surface

open MonoidalCategory

/-- The monoidal structure of the category of bordisms with `p₁`-structure: disjoint union. -/
instance monoidalCategory : MonoidalCategory P1Surface where
  tensorObj M N := M.sum N
  whiskerLeft M _ _ f := P1CobordismClass.tensor (𝟙 M) f
  whiskerRight f M := P1CobordismClass.tensor f (𝟙 M)
  tensorHom f g := P1CobordismClass.tensor f g
  tensorUnit := empty
  associator X Y Z := P1CobordismClass.isoOfDiffeo (.sumAssoc X Y Z)
  leftUnitor X := P1CobordismClass.isoOfDiffeo (.emptySum X)
  rightUnitor X := P1CobordismClass.isoOfDiffeo (.sumEmpty X)
  tensorHom_def {X₁ Y₁ X₂ _} f g :=
    ((P1CobordismClass.tensor_comp_tensor (M := X₁) (M' := X₂) f (𝟙 Y₁) (𝟙 X₂) g).trans
      (congrArg₂ P1CobordismClass.tensor (Category.comp_id f) (Category.id_comp g))).symm
  id_tensorHom_id := P1CobordismClass.id_tensor_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := P1CobordismClass.tensor_comp_tensor f₁ g₁ f₂ g₂
  whiskerLeft_id := P1CobordismClass.id_tensor_id
  id_whiskerRight := P1CobordismClass.id_tensor_id
  associator_naturality := P1CobordismClass.tensor_comp_sumAssoc
  leftUnitor_naturality := P1CobordismClass.tensor_comp_emptySum
  rightUnitor_naturality := P1CobordismClass.tensor_comp_sumEmpty
  pentagon := P1CobordismClass.pentagon
  triangle := P1CobordismClass.triangle

/-- The **`p₁`-structure bordism category** as a symmetric monoidal category.  Its objects are the
closed oriented surfaces with a `p₁`-structure on the tangent bundle stabilised to rank three, and
its morphisms are the compact oriented 3-dimensional bordisms with a `p₁`-structure that restricts
to those of the ends, up to diffeomorphism fixing the ends and homotopy of the structures relative
to the boundary.  Composition is gluing, the product is disjoint union, and the symmetry exchanges
the two parts of a disjoint union.

See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.61
Convention: objects and morphisms are `P1Surface` and `P1CobordismClass`; the coherence isomorphisms are the mapping cylinders of the canonical diffeomorphisms; the functor to the oriented bordism category is `forgetFunctor`. -/
instance symmetricCategory : SymmetricCategory P1Surface where
  braiding X Y := (P1CobordismClass.isoOfDiffeo (.sumComm X Y) : X.sum Y ≅ Y.sum X)
  braiding_naturality_right X _ _ f := P1CobordismClass.tensor_comp_sumComm (𝟙 X) f
  braiding_naturality_left f X := P1CobordismClass.tensor_comp_sumComm f (𝟙 X)
  hexagon_forward := P1CobordismClass.hexagon_forward
  hexagon_reverse := P1CobordismClass.hexagon_reverse
  symmetry := P1CobordismClass.symmetry

end P1Surface

end BordismB
