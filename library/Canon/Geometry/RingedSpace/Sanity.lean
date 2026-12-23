import Canon.Geometry.RingedSpace
import Mathlib.Geometry.Manifold.Sheaf.Smooth
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.PUnit
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of ringed spaces

The data and the sheaf law; the constant presheaf `ℤ` as a non-example; the real line with its
smooth functions and the spectrum of `ℤ` as examples; the category and its functor to spaces;
and the passage from Mathlib's ringed spaces, with sheaves of commutative rings.
-/

namespace Geometry.RingedSpaceSanity

open CategoryTheory TopologicalSpace Opposite TopCat AlgebraicGeometry

universe u

/-! ### The data and the sheaf law -/

/-- The sections over an open set form a ring and the restriction to a smaller open set is a ring
homomorphism: it keeps `1`, sums and products. -/
theorem restriction_ringHom (X : RingedSpace.{u}) {U V : Opens X.carrier} (h : U ≤ V)
    (a b : X.presheaf.obj (op V)) :
    (X.presheaf.map (homOfLE h).op).hom 1 = 1 ∧
      (X.presheaf.map (homOfLE h).op).hom (a + b) =
        (X.presheaf.map (homOfLE h).op).hom a + (X.presheaf.map (homOfLE h).op).hom b ∧
      (X.presheaf.map (homOfLE h).op).hom (a * b) =
        (X.presheaf.map (homOfLE h).op).hom a * (X.presheaf.map (homOfLE h).op).hom b :=
  ⟨map_one _, map_add _ _ _, map_mul _ _ _⟩

/-- Restriction from an open set to itself is the identity, and restricting in two steps is
restricting at once. -/
theorem restriction_id_comp (X : RingedSpace.{u}) {U V W : Opens X.carrier} (h : U ≤ V)
    (h' : V ≤ W) (a : X.presheaf.obj (op W)) :
    (X.presheaf.map (homOfLE (le_refl W)).op).hom a = a ∧
      (X.presheaf.map (homOfLE h).op).hom ((X.presheaf.map (homOfLE h').op).hom a) =
        (X.presheaf.map (homOfLE (h.trans h')).op).hom a := by
  refine ⟨?_, ?_⟩
  · have : (homOfLE (le_refl W)).op = 𝟙 (op W) := rfl
    rw [this, X.presheaf.map_id]
    rfl
  · have : (homOfLE (h.trans h')).op = (homOfLE h').op ≫ (homOfLE h).op := rfl
    rw [this, X.presheaf.map_comp]
    rfl

/-- The sheaf law: sections over the members of a family of open sets that agree on the overlaps
are the restrictions of exactly one section over the union. -/
theorem existsUnique_gluing (X : RingedSpace.{u}) {ι : Type u} (U : ι → Opens X.carrier)
    (s : ∀ i, X.presheaf.obj (op (U i)))
    (h : ∀ i j, (X.presheaf.map (Opens.infLELeft (U i) (U j)).op).hom (s i) =
      (X.presheaf.map (Opens.infLERight (U i) (U j)).op).hom (s j)) :
    ∃! t : X.presheaf.obj (op (iSup U)),
      ∀ i, (X.presheaf.map (Opens.leSupr U i).op).hom t = s i :=
  X.sheaf.existsUnique_gluing U s h

/-- The sections over the empty set form the zero ring. -/
theorem subsingleton_sections_bot (X : RingedSpace.{u}) :
    Subsingleton (X.presheaf.obj (op ⊥)) := by
  have hT : Limits.IsTerminal (X.presheaf.obj (op ⊥)) := X.sheaf.isTerminalOfEmpty
  let e : ULift.{u} (Polynomial ℤ) →+* Polynomial ℤ := ULift.ringEquiv.toRingHom
  let f (t : X.presheaf.obj (op ⊥)) : RingCat.of (ULift.{u} (Polynomial ℤ)) ⟶
      X.presheaf.obj (op ⊥) := RingCat.ofHom ((Polynomial.aeval t).toRingHom.comp e)
  have h01 : (0 : X.presheaf.obj (op ⊥)) = 1 := by
    have h := congrArg (fun g : RingCat.of (ULift.{u} (Polynomial ℤ)) ⟶ X.presheaf.obj (op ⊥) =>
      g.hom (ULift.up Polynomial.X)) (hT.hom_ext (f 0) (f 1))
    have h2 : Polynomial.aeval (0 : X.presheaf.obj (op ⊥)) (Polynomial.X : Polynomial ℤ) =
        Polynomial.aeval (1 : X.presheaf.obj (op ⊥)) (Polynomial.X : Polynomial ℤ) := h
    rwa [Polynomial.aeval_X, Polynomial.aeval_X] at h2
  exact subsingleton_of_zero_eq_one h01

/-! ### A presheaf of rings that is not a sheaf -/

/-- The constant presheaf with value `ℤ` on a point is not the structure presheaf of a ringed
space: its sections over the empty set are `ℤ`, not the zero ring. -/
theorem const_int_not_ringedSpace : ¬ ∃ X : RingedSpace.{0},
    X.toPresheafedSpace = PresheafedSpace.const (TopCat.of PUnit) (RingCat.of ℤ) := by
  rintro ⟨⟨P, hP⟩, rfl⟩
  have h : Subsingleton ℤ :=
    subsingleton_sections_bot ⟨PresheafedSpace.const (TopCat.of PUnit) (RingCat.of ℤ), hP⟩
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-! ### The real line with its smooth functions -/

open scoped Manifold ContDiff

/-- The real line with the sheaf of smooth real functions on its open subsets. -/
noncomputable def smoothLine : RingedSpace.{0} where
  carrier := TopCat.of ℝ
  presheaf := (smoothSheafRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).obj
  IsSheaf := (smoothSheafRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).property

/-- The sections of the smooth line over an open set `U` are the smooth functions `U → ℝ`. -/
theorem smoothLine_sections (U : Opens ℝ) :
    (smoothLine.presheaf.obj (op U) : Type) = C^∞⟮𝓘(ℝ), U; 𝓘(ℝ), ℝ⟯ :=
  rfl

/-- The restriction maps of the smooth line restrict functions. -/
theorem smoothLine_restriction {U V : Opens ℝ} (h : U ≤ V) (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯)
    (x : U) :
    (show C^∞⟮𝓘(ℝ), U; 𝓘(ℝ), ℝ⟯ from (smoothLine.presheaf.map (homOfLE h).op).hom f) x =
      f ⟨x, h x.2⟩ :=
  rfl

/-- The ring of global sections of the smooth line is not the zero ring: the functions `0` and
`1` differ at the origin. -/
theorem smoothLine_nontrivial : Nontrivial (smoothLine.presheaf.obj (op ⊤)) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' : (0 : C^∞⟮𝓘(ℝ), (⊤ : Opens ℝ); 𝓘(ℝ), ℝ⟯) = 1 := h
  have := congrArg (fun f : C^∞⟮𝓘(ℝ), (⊤ : Opens ℝ); 𝓘(ℝ), ℝ⟯ => f ⟨0, trivial⟩) h'
  exact zero_ne_one this

/-! ### From sheaves of commutative rings -/

/-- A ringed space in the sense of Mathlib, with a sheaf of commutative rings, is a ringed space:
the same space, the same sections, the commutativity forgotten. -/
noncomputable def ofCommRinged (X : AlgebraicGeometry.SheafedSpace.{u + 1, u, u} CommRingCat.{u}) :
    RingedSpace.{u} where
  carrier := X.carrier
  presheaf := X.presheaf ⋙ forget₂ CommRingCat RingCat
  IsSheaf := ((sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf).property

/-- The space of `ofCommRinged X` is that of `X`. -/
theorem ofCommRinged_carrier (X : AlgebraicGeometry.SheafedSpace.{u + 1, u, u} CommRingCat.{u}) :
    (ofCommRinged X).carrier = X.carrier :=
  rfl

/-- The sections of `ofCommRinged X` are those of `X`, and they commute. -/
theorem ofCommRinged_sections (X : AlgebraicGeometry.SheafedSpace.{u + 1, u, u} CommRingCat.{u})
    (U : Opens X.carrier) :
    ((ofCommRinged X).presheaf.obj (op U) : Type u) = X.presheaf.obj (op U) ∧
      ∀ a b : (ofCommRinged X).presheaf.obj (op U), a * b = b * a :=
  ⟨rfl, (mul_comm : ∀ a b : X.presheaf.obj (op U), a * b = b * a)⟩

/-- The spectrum of the integers. -/
noncomputable def specInt : RingedSpace.{0} :=
  ofCommRinged (Spec.sheafedSpaceObj (CommRingCat.of ℤ))

/-- The points of the spectrum of `ℤ` are the prime ideals of `ℤ`. -/
theorem specInt_carrier : (specInt.carrier : Type) = PrimeSpectrum ℤ :=
  rfl

/-- The ring of global sections of the spectrum of `ℤ` is `ℤ`. -/
theorem specInt_globalSections : Nonempty (ℤ ≃+* specInt.presheaf.obj (op ⊤)) :=
  ⟨(StructureSheaf.globalSectionsIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv⟩

/-! ### Rings that do not commute -/

/-- The rings of sections need not be commutative: on a point, the sheaf with sections the
`2 × 2` integer matrices over the point and the zero ring over the empty set. -/
theorem exists_noncommutative_sections :
    ∃ (X : RingedSpace.{0}) (a b : X.presheaf.obj (op ⊤)), a * b ≠ b * a := by
  classical
  let A : RingCat.{0} := RingCat.of (Matrix (Fin 2) (Fin 2) ℤ)
  let X : RingedSpace.{0} :=
    ⟨⟨TopCat.of PUnit, skyscraperPresheaf PUnit.unit A⟩, skyscraperPresheaf_isSheaf _ _⟩
  have hA : X.presheaf.obj (op ⊤) = A := if_pos trivial
  have key : ∀ B : RingCat.{0}, B = A → ∃ a b : B, a * b ≠ b * a := by
    rintro B rfl
    refine ⟨(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ),
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ), fun h => ?_⟩
    have h' : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] =
        !![0, 0; 1, 0] * !![0, 1; 0, 0] := h
    have h00 := congrFun (congrFun h' 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨X, key _ hA⟩

/-! ### The category -/

/-- Ringed spaces form a category. -/
theorem nonempty_category : Nonempty (Category.{u} RingedSpace.{u}) :=
  ⟨inferInstance⟩

/-- A morphism of ringed spaces has an underlying continuous map, and this is compatible with
identities and composition. -/
theorem base_id_comp {X Y Z : RingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (𝟙 X : X ⟶ X).hom.base = 𝟙 X.carrier ∧ (f ≫ g).hom.base = f.hom.base ≫ g.hom.base :=
  ⟨rfl, rfl⟩

/-- A morphism `f : X ⟶ Y` of ringed spaces gives, for each open set `U` of `Y`, a ring
homomorphism from the sections of `Y` over `U` to the sections of `X` over the preimage of `U`,
compatible with the restriction maps. -/
theorem hom_sections {X Y : RingedSpace.{u}} (f : X ⟶ Y) {U V : Opens Y.carrier} (h : U ≤ V)
    (a : Y.presheaf.obj (op V)) :
    (f.hom.c.app (op U)).hom ((Y.presheaf.map (homOfLE h).op).hom a) =
      (X.presheaf.map (homOfLE ((Opens.map f.hom.base).monotone h)).op).hom
        ((f.hom.c.app (op V)).hom a) := by
  have := f.hom.c.naturality (homOfLE h).op
  exact congrArg (fun g => g.hom a) this

/-- An open subset of a ringed space is a ringed space, and its inclusion is a morphism whose
underlying map is the inclusion of the subset. -/
theorem ofRestrict_base (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (X.ofRestrict U.isOpenEmbedding : X.restrict U.isOpenEmbedding ⟶ X).hom.base =
      U.inclusion' :=
  rfl

end Geometry.RingedSpaceSanity
