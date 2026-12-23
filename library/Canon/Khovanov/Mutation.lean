/-
Wehrli's variant of the formal Khovanov bracket: dotted cobordisms over the field with two
elements, modulo the sphere, dot and neck-cutting relations only.
-/
import Canon.BarNatan.Bracket
import Canon.BarNatan.DottedKob
import Canon.Khovanov.Mutation.Region
import Canon.Lemmas.BarNatan.BracketDegree
import Canon.Lemmas.BarNatan.DottedGrading
import Canon.Lemmas.Khovanov.MarkedRegion.EulerCharacteristic
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Category.Cat

/-!
# The formal Khovanov bracket over `𝔽₂` with a free three-dotted sphere

Bar-Natan's category `Cob³•/l` sets a component with two dots to zero.  The variant in which
Wehrli proved mutation invariance keeps only the sphere, dot and neck-cutting relations, over
the field with two elements: two dots on a component are then the sphere with three dots times
the component, and this sphere is free.  Setting it to zero gives Khovanov homology and setting
it to one gives Lee homology, both over the field with two elements.

## Main definitions

* `KhovanovB.Wehrli.CobEll k`: dotted cobordisms with `k` boundary points modulo the three
  relations.
* `KhovanovB.Wehrli.ShiftedEll U`: curves in the region `U` with quantum shifts and morphisms of
  degree zero.
* `KhovanovB.Wehrli.formalBracket`: the bracket of an oriented diagram, a complex over the
  formal direct sums of shifted smoothings.
-/

open CategoryTheory BarNatan Supplements

namespace Supplements

noncomputable section

namespace MarkedRegion

variable {R : MarkedRegion} {O₁ O₂ O₃ : R.Curve}

namespace DecoratedCobordism

/-- The quantum degree `e(S) - 2 d(S) + n₂ - n₁` of an embedded decorated cobordism `S` from
`O₁{n₁}` to `O₂{n₂}`.  Here the Euler measure `e(S)` is the Euler characteristic of the surface, the
alternating sum of its Betti numbers, minus half the number of marked points, and `d(S)` is the
number of dots. -/
def degree (S : DecoratedCobordism O₁ O₂) (n₁ n₂ : ℤ) : ℚ :=
  (∑ᶠ i : ℕ, (-1) ^ i * ((AlgebraicTopology.bettiNumber i S.surface).toNat : ℤ) : ℤ) -
    R.marked.card / 2 - 2 * S.dots.ncard + n₂ - n₁

theorem degree_eq (S : DecoratedCobordism O₁ O₂) (n₁ n₂ : ℤ) :
    S.degree n₁ n₂ = AlgebraicTopology.eulerCharacteristic S.surface - R.marked.card / 2 -
      2 * S.dots.ncard + n₂ - n₁ :=
  rfl

/-- The curtain over a curve has degree zero. -/
theorem degree_id (O : R.Curve) (n : ℤ) : (id O).degree n n = 0 := by
  have h1 : (id O).dots = ∅ := rfl
  have h2 : (2 : ℚ) * AlgebraicTopology.eulerCharacteristic (id O).surface = R.marked.card := by
    exact_mod_cast two_mul_eulerCharacteristic_id O
  rw [degree_eq, h1, Set.ncard_empty]
  push_cast
  linarith

/-- The degree of a stack is the sum of the degrees. -/
theorem degree_comp (S : DecoratedCobordism O₁ O₂) (T : DecoratedCobordism O₂ O₃) (n₁ n₂ n₃ : ℤ) :
    (S.comp T).degree n₁ n₃ = S.degree n₁ n₂ + T.degree n₂ n₃ := by
  have h := congrArg (Int.cast (R := ℚ)) (S.two_mul_eulerCharacteristic_comp T)
  push_cast at h
  simp only [degree_eq, ncard_dots_comp, Nat.cast_add]
  linarith

end DecoratedCobordism

/-- The objects `O{n}`: a curve `O` in the region with an integer `n`, its quantum shift. -/
def ShiftedCurve (R : MarkedRegion) : Type 1 :=
  ULift (CobEll R × ℤ)

namespace ShiftedCurve

/-- The curve `O` of `O{n}`. -/
def curve (X : R.ShiftedCurve) : CobEll R :=
  X.down.1

/-- The quantum shift `n` of `O{n}`. -/
def shift (X : R.ShiftedCurve) : ℤ :=
  X.down.2

/-- The morphisms of degree zero: the sums of decorated cobordisms each of which has degree zero. -/
def Hom (X Y : R.ShiftedCurve) : Submodule (ZMod 2) (X.curve ⟶ Y.curve) :=
  Submodule.span (ZMod 2)
    {f | ∃ S : DecoratedCobordism X.curve Y.curve, S.degree X.shift Y.shift = 0 ∧ f = .mk S}

theorem id_mem_hom (X : R.ShiftedCurve) : 𝟙 X.curve ∈ X.Hom X :=
  Submodule.subset_span ⟨_, DecoratedCobordism.degree_id X.curve X.shift, rfl⟩

theorem comp_mem_hom {X Y Z : R.ShiftedCurve} {f : X.curve ⟶ Y.curve} {g : Y.curve ⟶ Z.curve}
    (hf : f ∈ X.Hom Y) (hg : g ∈ Y.Hom Z) : f ≫ g ∈ X.Hom Z := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hg
      exact Submodule.subset_span ⟨S.comp T,
        by rw [S.degree_comp T X.shift Y.shift Z.shift, hS, hT, add_zero], Hom.comp_mk S T⟩
    | zero => simp
    | add g h _ _ hg hh => simpa only [Preadditive.comp_add] using add_mem hg hh
    | smul c g _ hg => simpa only [Linear.comp_smul] using Submodule.smul_mem _ c hg
  | zero => simp
  | add f h _ _ hf hh => simpa only [Preadditive.add_comp] using add_mem hf hh
  | smul c f _ hf => simpa only [Linear.smul_comp] using Submodule.smul_mem _ c hf

instance instCategory (R : MarkedRegion) : Category.{0} R.ShiftedCurve where
  Hom X Y := X.Hom Y
  id X := ⟨𝟙 X.curve, X.id_mem_hom⟩
  comp f g := ⟨f.1 ≫ g.1, comp_mem_hom f.2 g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

end ShiftedCurve

end MarkedRegion

/-- The regions of the plane with marked points on the boundary: the disc with `k` marked points for
a number `k`, and the closed regions with smooth boundary. -/
abbrev Region : Type :=
  ℕ ⊕ MarkedRegion

instance : Coe ℕ Region := ⟨.inl⟩

instance (k : ℕ) : OfNat Region k := ⟨.inl k⟩

end

end Supplements

namespace KhovanovB.Wehrli

variable {k : ℕ}

/-- The formal combinations over `𝔽₂` that the three local relations set to zero: a dotted
cobordism with a sphere without dots; the difference made by one further sphere with one dot; a
tube between two circles minus its two cuttings, each with a dot on one of the two new disks. -/
def localGen (O O' : Smoothing k) :
    Set (Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O') :=
  {x | (∃ C : DottedCobordism O O', (0, 0) ∈ C.closed ∧ x = Cob3Dot.freeMk (ZMod 2) C) ∨
    (∃ C : DottedCobordism O O',
      x = Cob3Dot.freeMk (ZMod 2) (C.addClosed 0 1) - Cob3Dot.freeMk (ZMod 2) C) ∨
    ∃ D : DottedCobordism (O.addLoops 2) O',
      x = Cob3Dot.freeMk (ZMod 2) ((DottedCobordism.neck O).comp D) -
        (Cob3Dot.freeMk (ZMod 2) ((DottedCobordism.caps O ![1, 0]).comp D) +
          Cob3Dot.freeMk (ZMod 2) ((DottedCobordism.caps O ![0, 1]).comp D))}

/-- The additive subgroup of formal combinations generated by the composites of the generators
of the local relations with arbitrary formal combinations on both sides. -/
noncomputable def localIdeal (X Y : Free (ZMod 2) (Cob3Dot k)) : AddSubgroup (X ⟶ Y) :=
  AddSubgroup.closure {y | ∃ (O O' : Smoothing k) (a : X ⟶ Cob3Dot.freeOf (ZMod 2) O)
    (x : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O')
    (b : Cob3Dot.freeOf (ZMod 2) O' ⟶ Y), x ∈ localGen O O' ∧ y = a ≫ x ≫ b}

/-- Two formal combinations are related when their difference lies in `localIdeal`. -/
def localRel (k : ℕ) : HomRel (Free (ZMod 2) (Cob3Dot k)) :=
  fun X Y f g => f - g ∈ localIdeal X Y

theorem comp_mem_localIdeal {X Y Z : Free (ZMod 2) (Cob3Dot k)} (f : X ⟶ Y) {y : Y ⟶ Z}
    (h : y ∈ localIdeal Y Z) : f ≫ y ∈ localIdeal X Z := by
  refine (AddSubgroup.closure_le ((localIdeal X Z).comap (Preadditive.leftComp Z f))).2 ?_ h
  rintro y ⟨O, O', a, x, b, hx, rfl⟩
  exact AddSubgroup.subset_closure
    ⟨O, O', f ≫ a, x, b, hx, by simp [Preadditive.leftComp]⟩

theorem mem_localIdeal_comp {X Y Z : Free (ZMod 2) (Cob3Dot k)} {y : X ⟶ Y}
    (h : y ∈ localIdeal X Y) (g : Y ⟶ Z) : y ≫ g ∈ localIdeal X Z := by
  refine (AddSubgroup.closure_le ((localIdeal X Z).comap (Preadditive.rightComp X g))).2 ?_ h
  rintro y ⟨O, O', a, x, b, hx, rfl⟩
  exact AddSubgroup.subset_closure
    ⟨O, O', a, x, b ≫ g, hx, by simp [Preadditive.rightComp]⟩

instance localRel.instCongruence : Congruence (localRel k) where
  equivalence :=
    { refl := fun f => show f - f ∈ localIdeal _ _ by simp
      symm := fun {f g} h => show g - f ∈ localIdeal _ _ by simpa using neg_mem h
      trans := fun {f g h} h₁ h₂ => show f - h ∈ localIdeal _ _ by simpa using add_mem h₁ h₂ }
  comp_left := fun f g g' h => show f ≫ g - f ≫ g' ∈ localIdeal _ _ by
    simpa [← Preadditive.comp_sub] using comp_mem_localIdeal f h
  comp_right := fun g h => by
    change _ ≫ g - _ ≫ g ∈ localIdeal _ _
    simpa [← Preadditive.sub_comp] using mem_localIdeal_comp h g

theorem localRel_add ⦃X Y : Free (ZMod 2) (Cob3Dot k)⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (hf : localRel k f₁ f₂) (hg : localRel k g₁ g₂) : localRel k (f₁ + g₁) (f₂ + g₂) := by
  change f₁ + g₁ - (f₂ + g₂) ∈ localIdeal X Y
  simpa [add_sub_add_comm] using add_mem hf hg

theorem localRel_smul (c : ZMod 2) ⦃X Y : Free (ZMod 2) (Cob3Dot k)⦄ (f₁ f₂ : X ⟶ Y)
    (h : localRel k f₁ f₂) : localRel k (c • f₁) (c • f₂) := by
  change c • f₁ - c • f₂ ∈ localIdeal X Y
  rw [← smul_sub, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  exact nsmul_mem h _

noncomputable instance localRel.instPreadditive :
    Preadditive (CategoryTheory.Quotient (localRel k)) :=
  Quotient.preadditive (localRel k) localRel_add

instance localRel.functor_additive :
    (CategoryTheory.Quotient.functor (localRel k)).Additive :=
  CategoryTheory.Quotient.functor_additive (localRel k) localRel_add

noncomputable instance localRel.instLinear :
    Linear (ZMod 2) (CategoryTheory.Quotient (localRel k)) :=
  Quotient.linear (ZMod 2) (localRel k) localRel_smul

noncomputable section

/-- Wehrli's category of decorated cobordisms for `k` boundary points: its objects are the
smoothings, and its morphisms are the `𝔽₂`-linear combinations of dotted cobordisms modulo the
smallest equivalence compatible with sums and composition in which

* a cobordism with a sphere without dots is zero,
* a sphere with exactly one dot may be removed, and
* a tube is the sum of its two cuttings, one of the two new disks carrying one more dot.

A component with two dots is not set to zero, and the sphere with three dots is free.

Forgetting the embedding is an equivalence onto this category from the category of decorated
cobordisms embedded in the cylinder over the disc, by
`ComparisonTheorems.WehrliEmbedded.exists_forgetsEmbedding_proved`.

See more: wehrli-mutation-invariance-khovanov p.5
Convention: cobordisms are un-embedded, known by the genus, dots and boundary of each component as in `BarNatan.Cob3Dot`, so a tube is any annulus; `U` is a disc. -/
def CobEll (k : ℕ) : Type 1 := CategoryTheory.Quotient (localRel k)
deriving Category, Preadditive

instance CobEll.instLinear : Linear (ZMod 2) (CobEll k) := localRel.instLinear

/-- The functor that takes a formal combination of dotted cobordisms to its class. -/
def CobEll.quotient (k : ℕ) : Free (ZMod 2) (Cob3Dot k) ⥤ CobEll k :=
  CategoryTheory.Quotient.functor (localRel k)

instance CobEll.quotient_additive (k : ℕ) : (CobEll.quotient k).Additive :=
  localRel.functor_additive

instance CobEll.quotient_full (k : ℕ) : (CobEll.quotient k).Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor (localRel k)).Full

/-- A smoothing as an object of `CobEll k`. -/
def CobEll.of (O : Smoothing k) : CobEll k :=
  (CobEll.quotient k).obj (Cob3Dot.freeOf (ZMod 2) O)

/-- The class of a dotted cobordism. -/
def CobEll.homMk {O O' : Smoothing k} (C : DottedCobordism O O') :
    CobEll.of O ⟶ CobEll.of O' :=
  (CobEll.quotient k).map (Cob3Dot.freeMk (ZMod 2) C)

theorem CobEll.homMk_id (O : Smoothing k) :
    CobEll.homMk (DottedCobordism.id O) = 𝟙 (CobEll.of O) :=
  (Free.embedding (ZMod 2) (Cob3Dot k) ⋙ CobEll.quotient k).map_id _

theorem CobEll.homMk_comp {O O' O'' : Smoothing k} (C : DottedCobordism O O')
    (C' : DottedCobordism O' O'') :
    CobEll.homMk C ≫ CobEll.homMk C' = CobEll.homMk (C.comp C') :=
  ((Free.embedding (ZMod 2) (Cob3Dot k) ⋙ CobEll.quotient k).map_comp _ _).symm

/-- A cobordism without dots as a morphism of `CobEll k`. -/
def toEll (k : ℕ) : Cob3 k ⥤ CobEll k :=
  Cob3.toDot k ⋙ Free.embedding (ZMod 2) (Cob3Dot k) ⋙ CobEll.quotient k

/-- The `𝔽₂`-combinations of dotted cobordisms of degree `d` from `O` to `O'`: the Euler
measure of the surface minus twice the number of dots is `d`. -/
def CobEll.homogeneous (O O' : Smoothing k) (d : ℤ) :
    Submodule (ZMod 2) (CobEll.of O ⟶ CobEll.of O') :=
  Submodule.span (ZMod 2) {f | ∃ C : DottedCobordism O O', C.deg = d ∧ f = CobEll.homMk C}

theorem CobEll.id_mem_homogeneous (O : Smoothing k) :
    𝟙 (CobEll.of O) ∈ CobEll.homogeneous O O 0 :=
  Submodule.subset_span ⟨_, DottedCobordism.deg_id O, (CobEll.homMk_id O).symm⟩

theorem CobEll.comp_mem_homogeneous {O O' O'' : Smoothing k} {d d' : ℤ}
    {f : CobEll.of O ⟶ CobEll.of O'} {g : CobEll.of O' ⟶ CobEll.of O''}
    (hf : f ∈ CobEll.homogeneous O O' d) (hg : g ∈ CobEll.homogeneous O' O'' d') :
    f ≫ g ∈ CobEll.homogeneous O O'' (d + d') := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, rfl, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨C', rfl, rfl⟩ := hy
      exact Submodule.subset_span
        ⟨C.comp C', DottedCobordism.deg_comp C C', CobEll.homMk_comp C C'⟩
    | zero => simp
    | add y z _ _ hy hz => simpa only [Preadditive.comp_add] using add_mem hy hz
    | smul c y _ hy => simpa only [Linear.comp_smul] using Submodule.smul_mem _ c hy
  | zero => simp
  | add x y _ _ hx hy => simpa only [Preadditive.add_comp] using add_mem hx hy
  | smul c x _ hx => simpa only [Linear.smul_comp] using Submodule.smul_mem _ c hx

/-- The objects `O{m}`: a smoothing `O` with an integer `m`, its quantum shift. -/
abbrev ShiftedEll.Obj (k : ℕ) : Type 1 := Smoothing k × ℤ

/-- The smoothing of `O{m}`. -/
abbrev ShiftedEll.Obj.smoothing (X : ShiftedEll.Obj k) : Smoothing k := X.1

/-- The quantum shift of `O{m}`. -/
abbrev ShiftedEll.Obj.shift (X : ShiftedEll.Obj k) : ℤ := X.2

/-- Morphisms of degree zero between shifted smoothings. -/
abbrev ShiftedEll.Hom (X Y : ShiftedEll.Obj k) : Type :=
  CobEll.homogeneous X.smoothing Y.smoothing (X.shift - Y.shift)

instance ShiftedEll.instCategory : Category.{0} (ShiftedEll.Obj k) where
  Hom := ShiftedEll.Hom
  id X := ⟨𝟙 _, by simpa using CobEll.id_mem_homogeneous X.smoothing⟩
  comp f g := ⟨f.1 ≫ g.1, by simpa using CobEll.comp_mem_homogeneous f.2 g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- **Wehrli's category with quantum gradings** over a region `U` of the plane with a finite set `P`
of marked points on its boundary.  The objects `O{m}` are the curves `O` in `U` with boundary `P`,
each with an integer `m`.  The morphisms `O{m} ⟶ O'{m'}` are the combinations over `𝔽₂` of the
decorated cobordisms from `O` to `O'` with `e - 2 (number of dots) + m' - m = 0`, modulo the three
local relations.  Here `e` is the Euler measure.

Over a closed region with smooth boundary, curves and surfaces are embedded, as in
`Supplements.MarkedRegion.CobEll`.  Over the disc they are those of `CobEll`.  Forgetting the
embedding is an equivalence onto this category from the one of the decorated cobordisms embedded in
the cylinder over the disc, by
`Supplements.MarkedRegion.IsDisc.exists_isEquivalence_shiftedEll`.

See more: wehrli-mutation-invariance-khovanov p.6
Convention: the boundary of `U` is smooth; a morphism of degree zero is a sum of decorated cobordisms of degree zero; over the disc curves and surfaces are taken without their embedding, which gives an equivalent category. -/
abbrev ShiftedEll : Region → Cat.{0, 1}
  | .inl k => ⟨ShiftedEll.Obj k, ShiftedEll.instCategory⟩
  | .inr R => ⟨R.ShiftedCurve, MarkedRegion.ShiftedCurve.instCategory R⟩

instance ShiftedEll.instPreadditive : Preadditive (ShiftedEll k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ShiftedEll.Hom X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The functor that forgets the shifts. -/
def ShiftedEll.forget (k : ℕ) : ShiftedEll k ⥤ CobEll k where
  obj X := CobEll.of X.smoothing
  map f := f.1

instance ShiftedEll.forget_additive : (ShiftedEll.forget k).Additive where

instance ShiftedEll.forget_faithful : (ShiftedEll.forget k).Faithful where
  map_injective h := Subtype.ext h

variable {s : List Bool}

/-- In `CobEll` every morphism is its own negative. -/
theorem CobEll.zsmul_neg_one_pow {X Y : CobEll k} (f : X ⟶ Y) (m : ℕ) :
    ((-1 : ℤ) ^ m) • f = f := by
  have h : -f = f := by
    rw [← neg_one_smul (ZMod 2) f, show (-1 : ZMod 2) = 1 from by decide, one_smul]
  rcases neg_one_pow_eq_or ℤ m with hm | hm <;> simp [hm, h]

/-- The saddle between two states of a diagram that differ at one crossing, as a morphism of
`CobEll`, and zero for two states that do not form an edge of the cube. -/
def edgeMor (T : OrientedTangleDiagram s) (e e' : T.State) :
    CobEll.of (T.smoothing e) ⟶ CobEll.of (T.smoothing e') :=
  if IsCubeEdge e e' then CobEll.homMk (DottedCobordism.ofCobordism (T.cubeCob e e')) else 0

theorem sum_edgeMor_comp (T : OrientedTangleDiagram s) (e e'' : T.State) :
    ∑ e' : T.State, edgeMor T e e' ≫ edgeMor T e' e'' = 0 := by
  have key := cubeEdge_comp_sum (C := CobEll s.length)
    (fun u v : T.State => (toEll s.length).map (Cob3.homMk (T.cubeCob u v)))
    (fun u u₁ u₂ v h₁ h₁' h₂ h₂' => ?_) inferInstance e e''
  · refine Eq.trans (Finset.sum_congr rfl fun e' _ => ?_) key
    unfold edgeMor cubeEdge cubeSign
    simp only [CobEll.zsmul_neg_one_pow]
    rfl
  · have hmk : ∀ a b : T.State, (Free.lift ℤ (toEll s.length)).map (T.cubeFreeMap a b) =
        (toEll s.length).map (Cob3.homMk (T.cubeCob a b)) := fun a b =>
      (Free.lift_map_single ℤ (toEll s.length) (Cob3.homMk (T.cubeCob a b)) 1).trans (one_smul ℤ _)
    have h' := congrArg (Free.lift ℤ (toEll s.length)).map
      (T.cubeFreeMap_comm u u₁ u₂ v h₁ h₁' h₂ h₂')
    rw [Functor.map_comp, Functor.map_comp, hmk, hmk, hmk, hmk] at h'
    exact h'

theorem edgeMor_mem_homogeneous (T : OrientedTangleDiagram s) (e e' : T.State) :
    edgeMor T e e' ∈ CobEll.homogeneous (T.smoothing e) (T.smoothing e') (-1) := by
  unfold edgeMor
  split_ifs with h
  · refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism,
      T.degree_cubeCob_of_isCubeEdge h, h.2]
    push_cast
    ring
  · exact zero_mem _

/-- Wehrli's formal Khovanov bracket `Kh(T)` of an oriented tangle diagram, in particular of a
link diagram: in homological degree `r` the formal direct sum of the smoothings with
`r + n₋` one-smoothings, each shifted by the number of one-smoothings plus `n₊ - 2 n₋`, that is
by `r + n₊ - n₋`; the entries of the differential are the saddles without dots between the
states that differ at one crossing, and zero otherwise. The diagram is drawn in a disc, which is
the region `U` here. Two link diagrams have homotopy equivalent brackets if and only if their
Khovanov homologies over `𝔽₂` have equal dimensions in every homological and quantum degree
(`KhovanovB.Wehrli.nonempty_homotopyEquiv_formalBracket_iff`).

See more: bar-natan-tangles-cobordisms p.26
See more: wehrli-mutation-invariance-khovanov p.7
Convention: the shift is the one of Bar-Natan, whom the source follows, `|ε| + n₊ - 2n₋`; the source prints `i` for `|ε| = i + n₋` there, which is not invariant under the second Reidemeister move; the summands are indexed by the states, with no order. -/
def formalBracket (T : OrientedTangleDiagram s) :
    CochainComplex (Mat_ (ShiftedEll s.length)) ℤ :=
  CochainComplex.of
    (fun r => ⟨{e : T.State // (cubeHeight e : ℤ) = r + T.numNegative}, fun e =>
      ⟨T.smoothing e.1, r + T.numPositive - T.numNegative⟩⟩)
    (fun r e e' => ⟨edgeMor T e.1 e'.1, by
      convert edgeMor_mem_homogeneous T e.1 e'.1 using 2
      ring⟩)
    (fun r => by
      funext e e''
      refine Subtype.ext (((ShiftedEll.forget _).map_sum _ _).trans ?_)
      refine Eq.trans ?_ (sum_edgeMor_comp T e.1 e''.1)
      refine Eq.trans ?_ (Finset.sum_subset
        (Finset.filter_subset (fun u => (cubeHeight u : ℤ) = r + 1 + T.numNegative) Finset.univ)
        fun u _ hu => ?_)
      · exact (Finset.sum_subtype _ (by simp)
          fun u => edgeMor T e.1 u ≫ edgeMor T u e''.1).symm
      · have hne : ¬ IsCubeEdge e.1 u := fun h => hu (Finset.mem_filter.2
          ⟨Finset.mem_univ u, by rw [h.2]; push_cast; linarith [e.2]⟩)
        simp [edgeMor, hne]
        rfl)

end

end KhovanovB.Wehrli
