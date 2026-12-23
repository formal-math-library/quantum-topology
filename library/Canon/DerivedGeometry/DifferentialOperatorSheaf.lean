import Canon.DerivedGeometry.DifferentialOperator
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The sheaf of differential operators of a scheme over a ring

For a scheme `X` over `Spec k`, a differential operator on an open `U` is a compatible family of
`k`-linear endomorphisms of the sections of `O_X` on the opens `V ≤ U` whose order is bounded
near every point of `U`. These form a sheaf of (non-commutative) rings `differentialOperatorSheaf X`,
with a map `structureToDifferentialOperatorSheaf X` from `O_X`.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The `k`-algebra structure on the sections of a scheme over `Spec k` on an open set. -/
@[implicit_reducible]
def sectionsAlgebra (V : X.left.Opens) : Algebra k Γ(X.left, V) :=
  (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ V (le_top.trans_eq X.hom.preimage_top.symm)).hom).toAlgebra

section Local

attribute [local instance] sectionsAlgebra

/-- Restriction of sections, as a map of `k`-algebras. -/
def restrictSections {V W : X.left.Opens} (h : W ≤ V) : Γ(X.left, V) →ₐ[k] Γ(X.left, W) where
  __ := (X.left.presheaf.map (homOfLE h).op).hom
  commutes' c := by
    change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ V (le_top.trans_eq X.hom.preimage_top.symm)) ≫
        X.left.presheaf.map (homOfLE h).op).hom c =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ W (le_top.trans_eq X.hom.preimage_top.symm)).hom c
    rw [Category.assoc, Scheme.Hom.appLE_map]

@[simp]
theorem restrictSections_self (V : X.left.Opens) (s : Γ(X.left, V)) :
    restrictSections X le_rfl s = s := by
  change (X.left.presheaf.map (homOfLE (le_refl V)).op).hom s = s
  rw [show (homOfLE (le_refl V)).op = 𝟙 (op V) from rfl, X.left.presheaf.map_id]
  rfl

@[simp]
theorem restrictSections_restrictSections {V W T : X.left.Opens} (h : W ≤ V) (h' : T ≤ W)
    (s : Γ(X.left, V)) :
    restrictSections X h' (restrictSections X h s) = restrictSections X (h'.trans h) s := by
  change (X.left.presheaf.map (homOfLE h).op ≫ X.left.presheaf.map (homOfLE h').op).hom s =
    (X.left.presheaf.map (homOfLE (h'.trans h)).op).hom s
  rw [← X.left.presheaf.map_comp]
  rfl

/-- A family of `k`-linear endomorphisms of the sections on all the opens contained in `U`. -/
abbrev SectionwiseEnd (U : X.left.Opens) : Type u :=
  ∀ V : {V : X.left.Opens // V ≤ U}, Module.End k Γ(X.left, V.1)

/-- The family commutes with restrictions, and every point of `U` has a neighbourhood on whose
opens its order is bounded. -/
def IsLocalOperator (U : X.left.Opens) (P : SectionwiseEnd X U) : Prop :=
  (∀ (V W : {V : X.left.Opens // V ≤ U}) (h : W.1 ≤ V.1) (s : Γ(X.left, V.1)),
      restrictSections X h (P V s) = P W (restrictSections X h s)) ∧
    ∀ x ∈ U, ∃ W : X.left.Opens, x ∈ W ∧ ∃ n : ℕ, ∀ V : {V : X.left.Opens // V ≤ U}, V.1 ≤ W →
      IsDifferentialOperatorLE Γ(X.left, V.1) n (P V)

/-- The `k`-algebra `D_X(U)` of differential operators on an open `U` of a scheme `X` over `k`:
the endomorphisms of the sheaf `O_U` of `k`-modules which have finite order near every point.

See more: Grothendieck, EGA IV 16.8 -/
def differentialOperatorsOn (U : X.left.Opens) : Subalgebra k (SectionwiseEnd X U) where
  carrier := {P | IsLocalOperator X U P}
  mul_mem' := by
    rintro P Q ⟨hP, hP'⟩ ⟨hQ, hQ'⟩
    refine ⟨fun V W h s => ?_, fun x hx => ?_⟩
    · simp [hP V W h, hQ V W h]
    · obtain ⟨W, hW, m, hm⟩ := hP' x hx
      obtain ⟨W', hW', n, hn⟩ := hQ' x hx
      exact ⟨W ⊓ W', ⟨hW, hW'⟩, m + n, fun V hV =>
        (hm V (hV.trans inf_le_left)).comp (hn V (hV.trans inf_le_right))⟩
  one_mem' :=
    ⟨fun _ _ _ _ => rfl, fun x _ => ⟨⊤, trivial, 0, fun _ _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro P Q ⟨hP, hP'⟩ ⟨hQ, hQ'⟩
    refine ⟨fun V W h s => ?_, fun x hx => ?_⟩
    · simp [hP V W h, hQ V W h]
    · obtain ⟨W, hW, m, hm⟩ := hP' x hx
      obtain ⟨W', hW', n, hn⟩ := hQ' x hx
      exact ⟨W ⊓ W', ⟨hW, hW'⟩, max m n, fun V hV =>
        ((hm V (hV.trans inf_le_left)).mono (le_max_left m n)).add
          ((hn V (hV.trans inf_le_right)).mono (le_max_right m n))⟩
  zero_mem' :=
    ⟨fun _ _ _ _ => by simp,
      fun x _ => ⟨⊤, trivial, 0, fun _ _ => IsDifferentialOperatorLE.zero 0⟩⟩
  algebraMap_mem' c :=
    ⟨fun V W h s => by simp [Pi.algebraMap_apply],
      fun x _ => ⟨⊤, trivial, 0, fun _ _ a m => by simp [Pi.algebraMap_apply]⟩⟩

theorem mem_differentialOperatorsOn {U : X.left.Opens} {P : SectionwiseEnd X U} :
    P ∈ differentialOperatorsOn X U ↔ IsLocalOperator X U P :=
  Iff.rfl

/-- Restriction of differential operators to a smaller open. -/
def restrictOperators {U U' : X.left.Opens} (h : U' ≤ U) :
    differentialOperatorsOn X U →ₐ[k] differentialOperatorsOn X U' :=
  AlgHom.codRestrict
    ((AlgHom.pi fun V : {V : X.left.Opens // V ≤ U'} =>
      Pi.evalAlgHom k (fun V : {V : X.left.Opens // V ≤ U} => Module.End k Γ(X.left, V.1))
        ⟨V.1, V.2.trans h⟩).comp (differentialOperatorsOn X U).val)
    _ fun P => ⟨fun V W hVW s => P.2.1 ⟨V.1, V.2.trans h⟩ ⟨W.1, W.2.trans h⟩ hVW s,
      fun x hx => by
        obtain ⟨W, hW, n, hn⟩ := P.2.2 x (h hx)
        exact ⟨W, hW, n, fun V hV => hn ⟨V.1, V.2.trans h⟩ hV⟩⟩

@[simp]
theorem restrictOperators_apply {U U' : X.left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn X U) (V : {V : X.left.Opens // V ≤ U'}) :
    (restrictOperators X h P).1 V = P.1 ⟨V.1, V.2.trans h⟩ :=
  rfl

/-- The presheaf of rings `U ↦ D_X(U)`. -/
def differentialOperatorPresheaf : TopCat.Presheaf RingCat.{u} X.left.toTopCat where
  obj U := RingCat.of (differentialOperatorsOn X U.unop)
  map i := RingCat.ofHom (restrictOperators X i.unop.le).toRingHom

theorem differentialOperatorPresheaf_isSheaf : (differentialOperatorPresheaf X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  -- restriction of `O_X` is separated and glues
  have hO := fun (V : X.left.Opens) (T : ι → X.left.Opens) (hT : ∀ i, T i ≤ V)
      (hcover : V ≤ iSup T) (b : ∀ i, Γ(X.left, T i))
      (hb : ∀ i j, restrictSections X (inf_le_left : T i ⊓ T j ≤ T i) (b i) =
        restrictSections X (inf_le_right : T i ⊓ T j ≤ T j) (b j)) =>
    X.left.sheaf.existsUnique_gluing' T V (fun i => homOfLE (hT i)) hcover b
      (fun i j => hb i j)
  have hcomp : ∀ i j (W : X.left.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
      (sf i).1 ⟨W, hi⟩ = (sf j).1 ⟨W, hj⟩ := fun i j W hi hj =>
    congrArg (fun P : differentialOperatorsOn X (U i ⊓ U j) => P.1 ⟨W, le_inf hi hj⟩) (hsf i j)
  have hcov : ∀ V : {V : X.left.Opens // V ≤ iSup U}, V.1 ≤ iSup fun i => V.1 ⊓ U i := by
    intro V
    rw [← inf_iSup_eq]
    exact le_inf le_rfl V.2
  have hglue : ∀ (V : {V : X.left.Opens // V ≤ iSup U}) (s : Γ(X.left, V.1)),
      ∃! t : Γ(X.left, V.1), ∀ i, restrictSections X inf_le_left t =
        (sf i).1 ⟨V.1 ⊓ U i, inf_le_right⟩ (restrictSections X inf_le_left s) := by
    intro V s
    refine hO V.1 (fun i => V.1 ⊓ U i) (fun i => inf_le_left) (hcov V) _ fun i j => ?_
    have hi : V.1 ⊓ U i ⊓ (V.1 ⊓ U j) ≤ U i := inf_le_left.trans inf_le_right
    have hj : V.1 ⊓ U i ⊓ (V.1 ⊓ U j) ≤ U j := inf_le_right.trans inf_le_right
    rw [(sf i).2.1 ⟨_, inf_le_right⟩ ⟨_, hi⟩ inf_le_left,
      (sf j).2.1 ⟨_, inf_le_right⟩ ⟨_, hj⟩ inf_le_right, hcomp i j _ hi hj]
    simp
  choose g hg hguniq using hglue
  let P : SectionwiseEnd X (iSup U) := fun V =>
    { toFun := g V
      map_add' := fun s t => (hguniq V (s + t) _ fun i => by simp [hg V s i, hg V t i]).symm
      map_smul' := fun c s => (hguniq V (c • s) _ fun i => by simp [hg V s i]).symm }
  have hP : ∀ i (V : {V : X.left.Opens // V ≤ iSup U}) (hV : V.1 ≤ U i),
      P V = (sf i).1 ⟨V.1, hV⟩ := by
    intro i V hV
    refine LinearMap.ext fun s => (hguniq V s _ fun j => ?_).symm
    rw [(sf i).2.1 ⟨V.1, hV⟩ ⟨V.1 ⊓ U j, inf_le_left.trans hV⟩ inf_le_left,
      hcomp i j _ (inf_le_left.trans hV) inf_le_right]
  have hmem : IsLocalOperator X (iSup U) P := by
    refine ⟨fun V W h s => ?_, fun x hx => ?_⟩
    · refine hguniq W _ _ fun i => ?_
      have hV := congrArg (restrictSections X (inf_le_inf_right (U i) h)) (hg V s i)
      rw [(sf i).2.1 ⟨_, inf_le_right⟩ ⟨_, inf_le_right⟩ (inf_le_inf_right (U i) h)] at hV
      simp only [restrictSections_restrictSections] at hV ⊢
      exact hV
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
      obtain ⟨W, hW, n, hn⟩ := (sf i).2.2 x hi
      refine ⟨W ⊓ U i, ⟨hW, hi⟩, n, fun V hV => ?_⟩
      rw [hP i V (hV.trans inf_le_right)]
      exact hn ⟨V.1, hV.trans inf_le_right⟩ (hV.trans inf_le_left)
  refine ⟨⟨P, hmem⟩, fun i => Subtype.ext (funext fun V => ?_), fun Q hQ => ?_⟩
  · exact hP i ⟨V.1, V.2.trans (le_iSup U i)⟩ V.2
  · refine Subtype.ext (funext fun V => LinearMap.ext fun s => hguniq V s _ fun i => ?_)
    rw [Q.2.1 V ⟨V.1 ⊓ U i, inf_le_left.trans V.2⟩ inf_le_left]
    exact congrArg (fun R : differentialOperatorsOn X (U i) =>
      R.1 ⟨V.1 ⊓ U i, inf_le_right⟩ (restrictSections X inf_le_left s)) (hQ i)

/-- Multiplication by a function, as a differential operator of order zero on an open. -/
def mulOn (U : X.left.Opens) : Γ(X.left, U) →+* differentialOperatorsOn X U where
  toFun a := ⟨fun V => Algebra.lsmul k k Γ(X.left, V.1) (restrictSections X V.2 a),
    fun V W h s => by simp, fun x _ => ⟨⊤, trivial, 0, fun V _ => IsDifferentialOperatorLE.lsmul _⟩⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- The sheaf of rings `D_X` of Grothendieck differential operators of a scheme `X` over `k`,
whose sections on `U` are `differentialOperatorsOn X U`.

See more: Grothendieck, EGA IV 16.8 -/
def differentialOperatorSheaf : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u} :=
  ⟨differentialOperatorPresheaf X, differentialOperatorPresheaf_isSheaf X⟩

/-- The map of sheaves of rings `O_X → D_X` sending a function to multiplication by it. -/
def structureToDifferentialOperatorSheaf : X.left.ringCatSheaf ⟶ differentialOperatorSheaf X :=
  ⟨{ app := fun U => RingCat.ofHom (mulOn X U.unop)
     naturality := fun U V i => by
      refine RingCat.hom_ext (RingHom.ext fun a => Subtype.ext (funext fun W => ?_))
      exact congrArg (Algebra.lsmul k k _) (restrictSections_restrictSections X i.unop.le W.2 a) }⟩

end Local

end DerivedGeometry
