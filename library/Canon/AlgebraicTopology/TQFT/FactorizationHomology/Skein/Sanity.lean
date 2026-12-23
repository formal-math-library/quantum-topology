import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.CategoryTheory.Monoidal.Types.Basic

noncomputable section

open Set Topology CategoryTheory MonoidalCategory Limits TopologicalSpace

universe w u₁

section FactorizationAlgebra

variable {S : Type u₁} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]

/-- A locally constant factorization algebra on `ℝⁿ` sends the inclusion of the unit ball into
`ℝⁿ` to an isomorphism.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem LocallyConstantFactorizationAlgebra.isIso_map_ball_le_top (n : ℕ)
    (F : LocallyConstantFactorizationAlgebra (EuclideanSpace ℝ (Fin n)) S) :
    IsIso (F.toFunctor.map (homOfLE (le_top :
      (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) ≤ ⊤))) := by
  refine F.locallyConstant _ ⟨n, ⟨?_⟩⟩ ⟨n, ⟨?_⟩⟩
  · exact (Homeomorph.unitBall (E := EuclideanSpace ℝ (Fin n))).symm
  · exact (Homeomorph.setCongr Opens.coe_top).trans (Homeomorph.Set.univ _)

/-- On the empty space a locally constant factorization algebra has global value `𝟙`.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem LocallyConstantFactorizationAlgebra.nonempty_iso_unit_of_isEmpty
    (F : LocallyConstantFactorizationAlgebra Empty S) : Nonempty (F.toFunctor.obj ⊤ ≅ 𝟙_ S) := by
  have h : (⊤ : Opens Empty) = ⊥ := Subsingleton.elim _ _
  rw [h]
  have := F.isIso_unit
  exact ⟨(asIso F.unit).symm⟩

end FactorizationAlgebra

namespace FHSkeinSanity

section PointsModel

variable (X : Type) [TopologicalSpace X] (A : Type) [CommMonoid A]

/-- The sections over `U`: functions `X → A` equal to `1` off `U`. -/
abbrev Sect (U : Opens X) : Type := {f : X → A // ∀ x, x ∉ U → f x = 1}

/-- The pre-cosheaf `U ↦ ∏_{x ∈ U} A`, inclusions extending by `1`. -/
def sectFunctor : Opens X ⥤ Type where
  obj U := Sect X A U
  map {U V} h := TypeCat.ofHom fun f =>
    ⟨f.1, fun x hx => f.2 x fun hU => hx (leOfHom h hU)⟩

/-- The pointwise product of sections over `U` and `V`, a section over `U ⊔ V`. -/
def mulFun (U V : Opens X) (p : Sect X A U × Sect X A V) : Sect X A (U ⊔ V) :=
  ⟨p.1.1 * p.2.1, fun x hx => by
    have hx' : x ∉ U ∧ x ∉ V := by simpa [Opens.mem_sup] using hx
    simp [p.1.2 x hx'.1, p.2.2 x hx'.2]⟩

/-- The factorization map: pointwise product of sections. -/
def sectMul (U V : Opens X) :
    (sectFunctor X A).obj U ⊗ (sectFunctor X A).obj V ⟶ (sectFunctor X A).obj (U ⊔ V) :=
  TypeCat.ofHom (mulFun X A U V)

/-- The unit: the constant section `1` over `∅`. -/
def sectUnit : 𝟙_ Type ⟶ (sectFunctor X A).obj ⊥ :=
  TypeCat.ofHom fun _ => ⟨1, fun _ _ => rfl⟩

/-- The pointwise product of sections over disjoint opens is a bijection. -/
lemma bijective_mulFun (U V : Opens X) (h : Disjoint U V) :
    Function.Bijective (mulFun X A U V) := by
  classical
  have hUV : ∀ x, x ∈ U → x ∉ V := fun x hU hV =>
    Set.disjoint_left.mp (Opens.coe_disjoint.mpr h) hU hV
  constructor
  · rintro ⟨f, g⟩ ⟨f', g'⟩ hfg
    have hv : f.1 * g.1 = f'.1 * g'.1 := congrArg Subtype.val hfg
    have key : ∀ x, f.1 x = f'.1 x ∧ g.1 x = g'.1 x := by
      intro x
      have hx := congrFun hv x
      simp only [Pi.mul_apply] at hx
      by_cases hU : x ∈ U
      · have hV := hUV x hU
        rw [g.2 x hV, g'.2 x hV, mul_one, mul_one] at hx
        exact ⟨hx, by rw [g.2 x hV, g'.2 x hV]⟩
      · rw [f.2 x hU, f'.2 x hU, one_mul, one_mul] at hx
        exact ⟨by rw [f.2 x hU, f'.2 x hU], hx⟩
    exact Prod.ext (Subtype.ext (funext fun x => (key x).1))
      (Subtype.ext (funext fun x => (key x).2))
  · intro k
    refine ⟨(⟨fun x => if x ∈ U then k.1 x else 1, fun x hx => by simp [hx]⟩,
      ⟨fun x => if x ∈ U then 1 else k.1 x, fun x hx => ?_⟩), ?_⟩
    · by_cases hU : x ∈ U
      · simp [hU]
      · simp only [hU, if_false]
        exact k.2 x (by simp [Opens.mem_sup, hU, hx])
    · apply Subtype.ext
      funext x
      change (if x ∈ U then k.1 x else 1) * (if x ∈ U then 1 else k.1 x) = k.1 x
      by_cases hU : x ∈ U <;> simp [hU]

/-- The unit section is a bijection onto the sections over `∅`. -/
lemma isIso_sectUnit : IsIso (sectUnit X A) := by
  rw [isIso_iff_bijective]
  refine ⟨fun _ _ _ => rfl, fun f => ⟨PUnit.unit, ?_⟩⟩
  exact Subtype.ext (funext fun x => (f.2 x (fun h => h)).symm)

/-- A finite real vector space `ℝⁿ` is a point. -/
lemma subsingleton_of_finite_euclidean (n : ℕ) [Finite (EuclideanSpace ℝ (Fin n))] :
    Subsingleton (EuclideanSpace ℝ (Fin n)) := by
  by_contra hs
  rw [not_subsingleton_iff_nontrivial] at hs
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have : Finite ℝ := Finite.of_injective _ (smul_left_injective ℝ hv)
  exact not_finite ℝ

/-- On a finite space an open disk is a single point. -/
lemma isOpenDisk_point [Finite X] {U : Opens X} (hU : U.IsOpenDisk) :
    Subsingleton U ∧ Nonempty U := by
  obtain ⟨n, ⟨e⟩⟩ := hU
  have : Finite (EuclideanSpace ℝ (Fin n)) := Finite.of_equiv _ e.toEquiv
  have := subsingleton_of_finite_euclidean n
  exact ⟨e.toEquiv.subsingleton, ⟨e.symm 0⟩⟩

lemma eq_of_isOpenDisk [Finite X] {U V : Opens X} (h : U ≤ V) (hU : U.IsOpenDisk)
    (hV : V.IsOpenDisk) : U = V := by
  obtain ⟨-, ⟨u⟩⟩ := isOpenDisk_point X hU
  obtain ⟨hs, -⟩ := isOpenDisk_point X hV
  refine le_antisymm h fun v hv => ?_
  have : (⟨v, hv⟩ : V) = ⟨u.1, h u.2⟩ := Subsingleton.elim _ _
  rw [show v = u.1 from congrArg Subtype.val this]
  exact u.2

/-- On a finite space every Weiss cover of `U` has `U` as a member. -/
lemma exists_eq_of_isWeissCover [Finite X] (U : Opens X) {ι : Type} (V : ι → Opens X)
    (hV : U.IsWeissCover V) : ∃ i, V i = U := by
  obtain ⟨i, hi⟩ := hV.2 (Set.toFinite (U : Set X)).toFinset (by simp)
  exact ⟨i, le_antisymm (hV.1 i) (by simpa using hi)⟩

/-- Weiss gluing on a finite space: the cover contains `U`, the top of the diagram. -/
def weissIsColimit [Finite X] (U : Opens X) {ι : Type} (V : ι → Opens X)
    (hV : U.IsWeissCover V) :
    IsColimit ((sectFunctor X A).mapCocone (U.weissCocone V hV.1)) := by
  have hi := exists_eq_of_isWeissCover X U V hV
  let top : {W : Opens X // ∃ i, W ≤ V i} := ⟨U, hi.choose, hi.choose_spec.ge⟩
  have hle : ∀ j : {W : Opens X // ∃ i, W ≤ V i}, j ≤ top := fun j =>
    j.2.choose_spec.trans (hV.1 _)
  exact
    { desc := fun s => s.ι.app top
      fac := fun s j => by
        rw [← s.w (homOfLE (hle j))]
        rfl
      uniq := fun s m hm => by
        rw [← hm top]
        rfl }

/-- The factorization algebra `U ↦ ∏_{x ∈ U} A` of a commutative monoid `A` on a finite space
`X`, with values in `Type` (cartesian symmetric monoidal). -/
def pointsAlgebra [Finite X] : LocallyConstantFactorizationAlgebra X Type where
  toFunctor := sectFunctor X A
  locallyConstant {U V} h hU hV := by
    obtain rfl := eq_of_isOpenDisk X h hU hV
    rw [isIso_iff_bijective]
    exact ⟨fun _ _ e => e, fun f => ⟨f, rfl⟩⟩
  mul U V _ := sectMul X A U V
  isIso_mul U V h := by
    rw [isIso_iff_bijective]
    exact bijective_mulFun X A U V h
  unit := sectUnit X A
  isIso_unit := isIso_sectUnit X A
  mul_naturality _ _ _ := rfl
  mul_assoc U V W _ _ _ _ := by
    ext ⟨⟨f, g⟩, k⟩
    exact Subtype.ext (mul_assoc f.1 g.1 k.1)
  mul_comm U V _ := by
    ext ⟨f, g⟩
    exact Subtype.ext (mul_comm g.1 f.1)
  unit_mul U := by
    ext ⟨u, f⟩
    exact Subtype.ext (one_mul f.1)
  glue U _ V hV := ⟨weissIsColimit X A U V hV⟩

end PointsModel

/-- The locally constant factorization algebra on the two-point discrete space `Bool` with
stalk the multiplicative monoid `ℕ`: `F(U) = ℕ^U`, so `F(Bool) = ℕ × ℕ`, `F({x}) = ℕ`,
`F(∅) = pt`; inclusions extend by `1`, disjoint opens multiply pointwise.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
def boolNat_prepWitness : LocallyConstantFactorizationAlgebra Bool Type :=
  pointsAlgebra Bool ℕ

/-- Non-degeneracy: the global value `F(Bool) = ℕ × ℕ` has more than one element.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem boolNat_prepWitness_nontrivial :
    Nontrivial (boolNat_prepWitness.toFunctor.obj ⊤) :=
  ⟨⟨⟨1, fun _ _ => rfl⟩, ⟨fun _ => 2, fun x hx => absurd trivial hx⟩, fun h => by
    have := congrFun (congrArg Subtype.val h) true
    simp at this⟩⟩

end FHSkeinSanity

namespace FHSkeinSanity

/-- The open set `{m | 0 < m}` of the discrete space `ℕ`.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
def posNat : Opens ℕ := ⟨Set.Ioi 0, isOpen_discrete _⟩

/-- The open set `{m | 0 < m ∧ m < n}` of the discrete space `ℕ`.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
def posNatBelow (n : ℕ) : Opens ℕ := ⟨Set.Ioo 0 n, isOpen_discrete _⟩

/-- The singleton open `{b}` of the discrete space `Bool`.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
def boolPoint (b : Bool) : Opens Bool := ⟨{b}, isOpen_discrete _⟩

/-- Each `posNatBelow n` lies in `posNat`.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem posNatBelow_le (n : ℕ) : posNatBelow n ≤ posNat := fun _ hm => hm.1

/-- Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem isWeissCover_test :
    posNat.IsWeissCover posNatBelow ∧ ¬ (⊤ : Opens Bool).IsWeissCover boolPoint := by
  refine ⟨⟨posNatBelow_le, fun s hs => ⟨s.sup id + 1, fun m hm => ⟨hs hm, ?_⟩⟩⟩, ?_⟩
  · exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
  · rintro ⟨-, h⟩
    obtain ⟨i, hi⟩ := h {true, false} (fun x _ => by simp)
    have h1 : true ∈ ({i} : Set Bool) := hi (by simp)
    have h2 : false ∈ ({i} : Set Bool) := hi (by simp)
    rw [Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) (by simp)

/-- The Weiss cocone of the exhaustion `n ↦ (0, n)` of `(0, ∞) ⊆ ℕ` is a colimit cocone in
`Opens ℕ`: its apex is the union `(0, ∞)` of the diagram, so a wrong apex (the junk `⊤`, which
contains `0`, or `⊥`) is ruled out.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem weissCocone_test :
    Nonempty (IsColimit (posNat.weissCocone posNatBelow posNatBelow_le)) := by
  have key : ∀ s : Cocone (Monotone.functor
      (f := fun W : {W : Opens ℕ // ∃ i, W ≤ posNatBelow i} => W.1) fun _ _ h => h),
      posNat ≤ s.pt := fun s m hm =>
    leOfHom (s.ι.app ⟨posNatBelow (m + 1), m + 1, le_rfl⟩)
      (show m ∈ posNatBelow (m + 1) from ⟨hm, Nat.lt_succ_self m⟩)
  exact ⟨{ desc := fun s => homOfLE (key s)
           fac := fun _ _ => Subsingleton.elim _ _
           uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩

end FHSkeinSanity

namespace FHSkeinSanity

/-- Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem isOpenDisk_test :
    (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))).IsOpenDisk ∧
      ¬ (⊤ : Opens Bool).IsOpenDisk ∧ ¬ (⊥ : Opens Bool).IsOpenDisk := by
  refine ⟨⟨2, ⟨(Homeomorph.unitBall (E := EuclideanSpace ℝ (Fin 2))).symm⟩⟩, fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨hs, -⟩ := isOpenDisk_point Bool h
    have := hs.elim ⟨true, trivial⟩ ⟨false, trivial⟩
    exact Bool.noConfusion (congrArg Subtype.val this)
  · obtain ⟨-, ⟨⟨x, hx⟩⟩⟩ := isOpenDisk_point Bool h
    exact absurd hx (by simp)

end FHSkeinSanity

namespace FHSkeinSanity

/-- The clause `locallyConstant` does not ask for isomorphisms on every inclusion of opens that is
a retract in the literal sense. In the two-point discrete space `Bool` the open `{true}` is a
retract of `Bool` (the constant map to `true` is a continuous retraction, first conjunct), yet
some locally constant factorization algebra on `Bool` with values in `Type` (in the proof: the
points model `pointsAlgebra Bool ℕ` of this file, `U ↦ ℕ^U`) does not send the inclusion
`{true} ≤ Bool` to an isomorphism (second conjunct). So the condition stated is not that every
retract inclusion of opens be sent to an isomorphism.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem lcfa_exists_not_isIso_map_retract :
    (∃ r : C(Bool, ({true} : Set Bool)), ∀ x : ({true} : Set Bool), r x = x) ∧
      ∃ F : LocallyConstantFactorizationAlgebra Bool Type,
        ¬ IsIso (F.toFunctor.map (homOfLE (le_top :
          (⟨{true}, isOpen_discrete _⟩ : Opens Bool) ≤ ⊤))) := by
  refine ⟨⟨⟨fun _ => ⟨true, Set.mem_singleton true⟩, continuous_const⟩, fun x =>
    Subtype.ext (Set.mem_singleton_iff.mp x.2).symm⟩, pointsAlgebra Bool ℕ, fun h => ?_⟩
  rw [isIso_iff_bijective] at h
  obtain ⟨f, hf⟩ := h.2 ⟨fun _ => 2, fun x hx => absurd trivial hx⟩
  have h1 : f.1 false = 2 := congrFun (congrArg Subtype.val hf) false
  have h2 : f.1 false = 1 := f.2 false (by simp)
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- For disjoint opens `U` and `V`, the map `F(V) → F(U ⊔ V)` of a locally constant
factorization algebra is the factorization map fed by the unit on the `U` side:
`F(V) ≅ 𝟙 ⊗ F(V) → F(∅) ⊗ F(V) → F(U) ⊗ F(V) → F(U ⊔ V)`. It follows from the unit law
`unit_mul` and the naturality `mul_naturality` together.
Catalogue: qt-def-locally-constant-factorization-algebra-2. -/
theorem lcfa_map_le_sup_right_eq {X : Type*} [TopologicalSpace X] {S : Type u₁}
    [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
    (F : LocallyConstantFactorizationAlgebra X S) (U V : Opens X) (h : Disjoint U V) :
    F.toFunctor.map (homOfLE (le_sup_right : V ≤ U ⊔ V)) =
      (λ_ _).inv ≫ (F.unit ≫ F.toFunctor.map (homOfLE (bot_le : ⊥ ≤ U))) ▷ F.toFunctor.obj V ≫
        F.mul U V h := by
  have hn := F.mul_naturality (bot_le : ⊥ ≤ U) (le_refl V) h
  have hu := F.unit_mul V
  have hid : F.toFunctor.map (homOfLE (le_refl V)) = 𝟙 _ := by
    rw [← F.toFunctor.map_id]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [hid, tensorHom_id] at hn
  rw [comp_whiskerRight, Category.assoc, hn, ← Category.assoc (F.unit ▷ _), hu,
    Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  exact congrArg _ (Subsingleton.elim _ _)

end FHSkeinSanity

namespace FHSkeinSanity

universe u

/-- The whole of a one-point space is an open disk, the disk of dimension `0`: the dimension is
not fixed and may vanish. -/
theorem isOpenDisk_top_unit : (⊤ : Opens Unit).IsOpenDisk := by
  have : Unique (EuclideanSpace ℝ (Fin 0)) := ⟨⟨0⟩, fun v => by ext i; exact i.elim0⟩
  exact ⟨0, ⟨((Homeomorph.setCongr Opens.coe_top).trans (Homeomorph.Set.univ Unit)).trans
    (Homeomorph.homeomorphOfUnique _ _)⟩⟩

/-- The whole line `ℝ¹` is an open disk of dimension `1`, although it is not compact: disks are
open balls, not closed ones. -/
theorem isOpenDisk_top_line : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))).IsOpenDisk :=
  ⟨1, ⟨(Homeomorph.setCongr Opens.coe_top).trans (Homeomorph.Set.univ _)⟩⟩

/-- On a topological manifold of dimension `k` the open disks are the source's `Disk(X)`: the
open subsets homeomorphic to `ℝᵏ`. The dimension left open in the definition is then forced to be
`k`, by invariance of dimension. -/
theorem isOpenDisk_iff_of_chartedSpace (k : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] (U : Opens X) :
    U.IsOpenDisk ↔ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin k)) := by
  refine ⟨?_, fun h => ⟨k, h⟩⟩
  rintro ⟨n, ⟨e⟩⟩
  have hU : Nonempty U := ⟨e.symm 0⟩
  have h := Brouwer.finrank_eq_of_mem_source (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin k)))
    ((U.openPartialHomeomorphSubtypeCoe hU).symm.trans e.toOpenPartialHomeomorph)
    (chartAt (EuclideanSpace ℝ (Fin k)) (e.symm 0 : X)) (x := (e.symm 0 : X))
    (by simp) (mem_chart_source _ _)
  have hnk : n = k := by simpa using h
  subst hnk
  exact ⟨e⟩

/-- The members of a Weiss cover lie in the open that they cover: the whole space `Bool` is no
Weiss cover of its empty open. -/
theorem not_isWeissCover_bot_top :
    ¬ (⊥ : Opens Bool).IsWeissCover fun _ : Unit => (⊤ : Opens Bool) := fun h =>
  absurd (h.1 () (show true ∈ (⊤ : Opens Bool) from trivial)) (by simp)

/-- Every open is a Weiss cover of itself. -/
theorem isWeissCover_self {X : Type u} [TopologicalSpace X] (U : Opens X) :
    U.IsWeissCover fun _ : PUnit.{u + 1} => U :=
  ⟨fun _ => le_rfl, fun _ hs => ⟨PUnit.unit, hs⟩⟩

/-- A Weiss cover is an open cover: its members have union `U`. -/
theorem iSup_eq_of_isWeissCover {X : Type u} [TopologicalSpace X] (U : Opens X) {ι : Type u}
    (V : ι → Opens X) (hV : U.IsWeissCover V) : iSup V = U := by
  refine le_antisymm (iSup_le hV.1) fun x hx => ?_
  obtain ⟨i, hi⟩ := hV.2 {x} (by simpa using hx)
  exact Opens.mem_iSup.2 ⟨i, hi (by simp)⟩

section FiniteSubsets

variable (X : Type) [TopologicalSpace X]

/-- The pre-cosheaf `U ↦ {finite subsets of U}` on a space `X`, inclusions acting by the
identity on subsets. -/
def finSubsets : Opens X ⥤ Type where
  obj U := {s : Finset X // (s : Set X) ⊆ U}
  map {U V} h := TypeCat.ofHom fun s => ⟨s.1, fun _ hx => leOfHom h (s.2 hx)⟩

/-- Weiss gluing for finite subsets, on any space and for any Weiss cover: the finite subsets of
`U` are the colimit, over the opens `W` inside some member of the cover, of the finite subsets of
`W`. The cover need not contain `U`, and the value category `Type` is not thin. -/
def finSubsetsWeissIsColimit (U : Opens X) {ι : Type} (V : ι → Opens X)
    (hV : U.IsWeissCover V) :
    IsColimit ((finSubsets X).mapCocone (U.weissCocone V hV.1)) := by
  let J := {W : Opens X // ∃ i, W ≤ V i}
  have key : ∀ (s : Cocone (Monotone.functor (f := fun W : J => W.1) (fun _ _ h => h) ⋙
      finSubsets X)) (j j' : J) (t : Finset X) (h : (t : Set X) ⊆ j.1) (h' : (t : Set X) ⊆ j'.1),
      s.ι.app j ⟨t, h⟩ = s.ι.app j' ⟨t, h'⟩ := by
    intro s j j' t h h'
    obtain ⟨i, hi⟩ := j.2
    let j₀ : J := ⟨j.1 ⊓ j'.1, i, inf_le_left.trans hi⟩
    have h₀ : (t : Set X) ⊆ j₀.1 := fun x hx => ⟨h hx, h' hx⟩
    have hj : j₀ ≤ j := (inf_le_left : j.1 ⊓ j'.1 ≤ j.1)
    have hj' : j₀ ≤ j' := (inf_le_right : j.1 ⊓ j'.1 ≤ j'.1)
    have e₁ := ConcreteCategory.congr_hom (s.w (homOfLE hj)) ⟨t, h₀⟩
    have e₂ := ConcreteCategory.congr_hom (s.w (homOfLE hj')) ⟨t, h₀⟩
    exact e₁.trans e₂.symm
  have hcov : ∀ x : (finSubsets X).obj U, ∃ i, (x.1 : Set X) ⊆ V i := fun x => hV.2 x.1 x.2
  exact
    { desc := fun s => TypeCat.ofHom fun x =>
        s.ι.app ⟨V (hcov x).choose, (hcov x).choose, le_rfl⟩ ⟨x.1, (hcov x).choose_spec⟩
      fac := fun s j => by
        ext y
        exact key s _ j y.1 _ y.2
      uniq := fun s m hm => by
        ext x
        have := ConcreteCategory.congr_hom (hm ⟨V (hcov x).choose, (hcov x).choose, le_rfl⟩)
          ⟨x.1, (hcov x).choose_spec⟩
        exact this }

/-- Gluing of finite subsets characterises Weiss covers: if the members of a family lie in `U`
and the finite subsets of `U` are the colimit of its Weiss cocone, then the family is a Weiss
cover of `U`. -/
theorem isWeissCover_of_isColimit_finSubsets (U : Opens X) {ι : Type} (V : ι → Opens X)
    (hV : ∀ i, V i ≤ U) (hc : IsColimit ((finSubsets X).mapCocone (U.weissCocone V hV))) :
    U.IsWeissCover V := by
  classical
  refine ⟨hV, fun s hs => ?_⟩
  let d₁ : (finSubsets X).obj U ⟶ Bool := TypeCat.ofHom fun _ => true
  let d₂ : (finSubsets X).obj U ⟶ Bool :=
    TypeCat.ofHom fun x => decide (∃ i, (x.1 : Set X) ⊆ V i)
  have h : d₁ = d₂ := hc.hom_ext fun j => by
    ext y
    obtain ⟨i, hi⟩ := j.2
    exact (decide_eq_true (p := ∃ i, (y.1 : Set X) ⊆ V i) ⟨i, fun _ hx => hi (y.2 hx)⟩).symm
  have h' := ConcreteCategory.congr_hom h ⟨s, hs⟩
  exact of_decide_eq_true h'.symm

/-- Weiss gluing holds for the finite subsets of every Weiss cover. -/
theorem nonempty_isColimit_finSubsets_weissCocone (U : Opens X) {ι : Type} (V : ι → Opens X)
    (hV : U.IsWeissCover V) :
    Nonempty (IsColimit ((finSubsets X).mapCocone (U.weissCocone V hV.1))) :=
  ⟨finSubsetsWeissIsColimit X U V hV⟩

end FiniteSubsets

/-- Test (an infinite cover, in a category that is not thin): for the exhaustion `n ↦ (0, n)`
of `(0, ∞) ⊆ ℕ`, no member of which is `(0, ∞)`, the finite subsets of `(0, ∞)` are the colimit
of the finite subsets of the opens inside some `(0, n)`. -/
theorem finSubsets_weissCocone_posNat :
    Nonempty (IsColimit ((finSubsets ℕ).mapCocone
      (posNat.weissCocone posNatBelow posNatBelow_le))) :=
  nonempty_isColimit_finSubsets_weissCocone ℕ posNat posNatBelow isWeissCover_test.1

/-- Non-example: for the cover of `Bool` by its two points, an open cover that is not a Weiss
cover, the cocone of finite subsets is not a colimit: `{true, false}` lies in no member. -/
theorem not_isColimit_finSubsets_boolPoint :
    ¬ Nonempty (IsColimit ((finSubsets Bool).mapCocone
      ((⊤ : Opens Bool).weissCocone boolPoint fun _ => le_top))) := fun ⟨hc⟩ =>
  isWeissCover_test.2 (isWeissCover_of_isColimit_finSubsets Bool ⊤ boolPoint _ hc)

end FHSkeinSanity
