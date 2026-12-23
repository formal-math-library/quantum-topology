import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.Coordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.CoordinateFields

/-!
# The D-module of a flat connection

Let `X` be smooth over a field of characteristic zero and let vector fields act on the sections of
an `O`-module by a connection without curvature. Functions and vector fields generate, near every
point, an algebra of pairs of an operator and an endomorphism of sections which is the graph of a
map: this is the action of differential operators.

## Main definitions

* `DerivedGeometry.FlatConnection`: flat connections as actions of vector fields.
* `DerivedGeometry.FlatConnection.toDModule`: the sheaf of left D-modules.
* `DerivedGeometry.FlatConnection.forgetIso`: its underlying module.

## Main results

* `DerivedGeometry.FlatConnection.act_vectorField`, `DerivedGeometry.FlatConnection.act_mulOn`.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A connection without curvature on an `O`-module: an action of the vector fields on sections,
natural for restriction, linear over functions in the field, obeying the Leibniz rule, and
respecting commutators. -/
structure FlatConnection (N : X.left.Modules) where
  /-- The derivative along a vector field. -/
  app (W : X.left.Opens) (v : differentialOperatorsOn X W) (hv : IsVectorField v) :
    Γ(N, W) →+ Γ(N, W)
  /-- It commutes with restriction. -/
  res {W W' : X.left.Opens} (h : W' ≤ W) (v : differentialOperatorsOn X W) (hv : IsVectorField v)
    (s : Γ(N, W)) :
    N.res h (app W v hv s) = app W' (restrictOperators X h v) (hv.restrict h) (N.res h s)
  /-- It is additive in the field. -/
  app_add {W : X.left.Opens} {v w : differentialOperatorsOn X W} (hv : IsVectorField v)
    (hw : IsVectorField w) (s : Γ(N, W)) :
    app W (v + w) (hv.add hw) s = app W v hv s + app W w hw s
  /-- It is linear over functions in the field. -/
  app_mulOn {W : X.left.Opens} (c : Γ(X.left, W)) {v : differentialOperatorsOn X W}
    (hv : IsVectorField v) (s : Γ(N, W)) :
    app W (mulOn X W c * v) (hv.mulOn_mul c) s = c • app W v hv s
  /-- The Leibniz rule. -/
  leibniz {W : X.left.Opens} {v : differentialOperatorsOn X W} (hv : IsVectorField v)
    (a : Γ(X.left, W)) (s : Γ(N, W)) :
    app W v hv (a • s) = v.1 ⟨W, le_rfl⟩ a • s + a • app W v hv s
  /-- The curvature vanishes. -/
  flat {W : X.left.Opens} {v w : differentialOperatorsOn X W} (hv : IsVectorField v)
    (hw : IsVectorField w) (s : Γ(N, W)) :
    app W v hv (app W w hw s) - app W w hw (app W v hv s) =
      app W (v * w - w * v) (hv.commutator hw) s

namespace FlatConnection

variable {N : X.left.Modules}

/-- The scalars act on sections through the functions. -/
@[implicit_reducible]
def sectionsModule (N : X.left.Modules) (W : X.left.Opens) : Module k Γ(N, W) :=
  Module.compHom Γ(N, W) (algebraMap k Γ(X.left, W))

attribute [local instance] sectionsModule

/-- Scalars act on sections as constant functions. -/
theorem base_smul {W : X.left.Opens} (r : k) (s : Γ(N, W)) :
    r • s = algebraMap k Γ(X.left, W) r • s :=
  rfl

/-- Restriction in the presheaf of functions. -/
theorem res_smul' {U V : X.left.Opens} (h : V ≤ U) (r : Γ(X.left, U)) (s : Γ(N, U)) :
    N.res h (r • s) = restrictSections X h r • N.res h s :=
  res_smul h r s

variable (N) in
/-- Pairs of an operator on `W` and endomorphisms of the sections on the opens inside `W`. -/
abbrev Pairs (W : X.left.Opens) : Type u :=
  differentialOperatorsOn X W × ∀ V : {V : X.left.Opens // V ≤ W}, Module.End k Γ(N, V.1)

variable (N) in
/-- Restriction of pairs to a smaller open. -/
def restrictPair {W W' : X.left.Opens} (h : W' ≤ W) : Pairs N W →ₐ[k] Pairs N W' :=
  ((restrictOperators X h).comp (AlgHom.fst k _ _)).prod
    ((AlgHom.pi fun V : {V : X.left.Opens // V ≤ W'} =>
      Pi.evalAlgHom k (fun V : {V : X.left.Opens // V ≤ W} => Module.End k Γ(N, V.1))
        ⟨V.1, V.2.trans h⟩).comp (AlgHom.snd k _ _))

variable (N) in
/-- A function, as the pair of its two multiplications. -/
def functionPair (W : X.left.Opens) : Γ(X.left, W) →ₐ[k] Pairs N W :=
  AlgHom.prod
    { mulOn X W with
      commutes' := fun r => Subtype.ext (funext fun V => LinearMap.ext fun s => by
        change restrictSections X V.2 (algebraMap k _ r) * s = r • s
        rw [AlgHom.commutes, Algebra.smul_def]) }
    (AlgHom.pi fun V =>
      { toFun := fun a =>
          { toFun := fun s => restrictSections X V.2 a • s
            map_add' := smul_add _
            map_smul' := fun r s => by
              simp only [RingHom.id_apply, base_smul, smul_smul, mul_comm] }
        map_one' := LinearMap.ext fun s => by simp
        map_mul' := fun a b => LinearMap.ext fun s => by simp [mul_smul]
        map_zero' := LinearMap.ext fun s => by simp
        map_add' := fun a b => LinearMap.ext fun s => by simp [add_smul]
        commutes' := fun r => LinearMap.ext fun s => by
          change restrictSections X V.2 (algebraMap k _ r) • s = r • s
          rw [AlgHom.commutes]
          rfl })

@[simp]
theorem functionPair_fst {W : X.left.Opens} (a : Γ(X.left, W)) :
    (functionPair N W a).1 = mulOn X W a :=
  rfl

@[simp]
theorem functionPair_snd {W : X.left.Opens} (a : Γ(X.left, W))
    (V : {V : X.left.Opens // V ≤ W}) (s : Γ(N, V.1)) :
    (functionPair N W a).2 V s = restrictSections X V.2 a • s :=
  rfl

variable (c : FlatConnection N)

/-- A vector field, as the pair of its two derivations. -/
def fieldPair {W : X.left.Opens} (v : differentialOperatorsOn X W) (hv : IsVectorField v) :
    Pairs N W :=
  (v, fun V =>
    { toFun := c.app V.1 (restrictOperators X V.2 v) (hv.restrict V.2)
      map_add' := map_add _
      map_smul' := fun r s => by
        rw [RingHom.id_apply, base_smul, base_smul, c.leibniz,
          show (restrictOperators X V.2 v).1 ⟨V.1, le_rfl⟩ (algebraMap k _ r) = 0 from
            hv.algebraMap_eq_zero V r, zero_smul, zero_add] })

@[simp]
theorem fieldPair_fst {W : X.left.Opens} (v : differentialOperatorsOn X W) (hv : IsVectorField v) :
    (c.fieldPair v hv).1 = v :=
  rfl

@[simp]
theorem fieldPair_snd {W : X.left.Opens} (v : differentialOperatorsOn X W) (hv : IsVectorField v)
    (V : {V : X.left.Opens // V ≤ W}) (s : Γ(N, V.1)) :
    (c.fieldPair v hv).2 V s = c.app V.1 (restrictOperators X V.2 v) (hv.restrict V.2) s :=
  rfl

/-- The algebra generated by functions and vector fields, acting on functions and on sections. -/
def pairs (W : X.left.Opens) : Subalgebra k (Pairs N W) :=
  Algebra.adjoin k (Set.range (functionPair N W) ∪
    Set.range fun v : {v : differentialOperatorsOn X W // IsVectorField v} => c.fieldPair v.1 v.2)

theorem functionPair_mem {W : X.left.Opens} (a : Γ(X.left, W)) :
    functionPair N W a ∈ c.pairs W :=
  Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)

theorem fieldPair_mem {W : X.left.Opens} {v : differentialOperatorsOn X W}
    (hv : IsVectorField v) : c.fieldPair v hv ∈ c.pairs W :=
  Algebra.subset_adjoin (Or.inr ⟨⟨v, hv⟩, rfl⟩)

/-- Pairs restrict. -/
theorem restrictPair_mem {W W' : X.left.Opens} (h : W' ≤ W) {z : Pairs N W}
    (hz : z ∈ c.pairs W) : restrictPair N h z ∈ c.pairs W' := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨⟨v, hv⟩, rfl⟩
    · convert c.functionPair_mem (restrictSections X h a) using 1
      refine Prod.ext (Subtype.ext (funext fun V => LinearMap.ext fun s => ?_))
        (funext fun V => LinearMap.ext fun s => ?_)
      · change restrictSections X _ a * s = restrictSections X V.2 (restrictSections X h a) * s
        rw [restrictSections_restrictSections]
      · change restrictSections X (V.2.trans h) a • s =
          restrictSections X V.2 (restrictSections X h a) • s
        rw [restrictSections_restrictSections]
    · exact c.fieldPair_mem (hv.restrict h)
  | algebraMap r =>
    exact (AlgHom.commutes (restrictPair N h) r).symm ▸ Subalgebra.algebraMap_mem _ r
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The endomorphisms of a pair commute with restriction. -/
theorem pairs_natural {W : X.left.Opens} {z : Pairs N W} (hz : z ∈ c.pairs W)
    (V V' : {V : X.left.Opens // V ≤ W}) (h : V'.1 ≤ V.1) (s : Γ(N, V.1)) :
    N.res h (z.2 V s) = z.2 V' (N.res h s) := by
  induction hz using Algebra.adjoin_induction generalizing s with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨⟨v, hv⟩, rfl⟩
    · rw [functionPair_snd, functionPair_snd, res_smul', restrictSections_restrictSections]
    · exact c.res h _ _ s
  | algebraMap r =>
    change N.res h (algebraMap k Γ(X.left, V.1) r • s) = algebraMap k Γ(X.left, V'.1) r • _
    rw [res_smul', AlgHom.commutes]
    rfl
  | add a b _ _ ha hb =>
    change N.res h (a.2 V s + b.2 V s) = a.2 V' _ + b.2 V' _
    rw [← ha, ← hb]
    exact map_add (N.presheaf.map (homOfLE h).op).hom _ _
  | mul a b _ _ ha hb =>
    change N.res h (a.2 V (b.2 V s)) = a.2 V' (b.2 V' _)
    rw [ha, hb]

/-- The derivative along zero vanishes. -/
theorem app_zero {W : X.left.Opens} (s : Γ(N, W)) :
    c.app W 0 (IsVectorField.zero W) s = 0 := by
  have h := c.app_add (IsVectorField.zero W) (IsVectorField.zero W) s
  simp only [add_zero] at h
  exact left_eq_add.1 h

/-- Equal fields have equal derivatives. -/
theorem app_congr {W : X.left.Opens} {v w : differentialOperatorsOn X W} (hv : IsVectorField v)
    (hw : IsVectorField w) (e : v = w) (s : Γ(N, W)) : c.app W v hv s = c.app W w hw s := by
  subst e; rfl

/-- Sections of a module agree when they agree near every point. -/
theorem sections_ext {W : X.left.Opens} {s t : Γ(N, W)}
    (h : ∀ x ∈ W, ∃ (T : X.left.Opens) (hT : T ≤ W), x ∈ T ∧ N.res hT s = N.res hT t) : s = t := by
  choose T hT hx he using h
  let F : TopCat.Sheaf Ab.{u} X.left := ⟨N.presheaf, N.isSheaf⟩
  exact F.eq_of_locally_eq' (fun x : W => T x x.2) W
    (fun x => homOfLE (hT x x.2)) (fun x hxW => Opens.mem_iSup.2 ⟨⟨x, hxW⟩, hx x hxW⟩) s t
    fun x => he x x.2

section Coordinates

variable [CharZero k] {T : X.left.Opens} (hT : IsAffineOpen T) {n : ℕ}
  (x : CoordinateSystem k Γ(X.left, T) (Fin n))

omit [CharZero k] in
/-- Coordinates in the sense of the generation lemma. -/
theorem isCoordinateSystem : IsCoordinateSystem x.coord x.deriv where
  apply_self i := by simp
  apply_ne i j hij := by simp [hij]
  ext D hD := x.derivation_ext fun i => by rw [hD i]; rfl

/-- The pair of a coordinate field. -/
abbrev coordinatePair (i : Fin n) : Pairs N T :=
  c.fieldPair _ (isVectorField_coordinateField hT x i)

include hT in
omit [CharZero k] in
/-- In coordinates the pairs are generated by functions and coordinate fields. -/
theorem pairs_le_adjoin : c.pairs T ≤
    Algebra.adjoin k (Set.range (functionPair N T) ∪ Set.range (c.coordinatePair hT x)) := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨a, rfl⟩ | ⟨⟨v, hv⟩, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  have hsum : ∀ (s : Finset (Fin n)) (w : differentialOperatorsOn X T) (hw : IsVectorField w),
      w = ∑ i ∈ s, mulOn X T (v.1 ⟨T, le_rfl⟩ (x.coord i)) * coordinateField hT x i →
        c.fieldPair w hw ∈ Algebra.adjoin k
          (Set.range (functionPair N T) ∪ Set.range (c.coordinatePair hT x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w hw e
      rw [Finset.sum_empty] at e
      subst e
      convert zero_mem (Algebra.adjoin k
        (Set.range (functionPair N T) ∪ Set.range (c.coordinatePair hT x))) using 1
      refine Prod.ext rfl (funext fun V => LinearMap.ext fun t => ?_)
      exact c.app_zero t
    | insert i s hi ih =>
      intro w hw e
      have hw' : IsVectorField
          (∑ j ∈ s, mulOn X T (v.1 ⟨T, le_rfl⟩ (x.coord j)) * coordinateField hT x j) :=
        Finset.sum_induction _ IsVectorField (fun _ _ => IsVectorField.add) (IsVectorField.zero T)
          fun j _ => (isVectorField_coordinateField hT x j).mulOn_mul _
      rw [Finset.sum_insert hi] at e
      subst e
      convert add_mem (mul_mem
        (Algebra.subset_adjoin (R := k)
          (show functionPair N T (v.1 ⟨T, le_rfl⟩ (x.coord i)) ∈
            Set.range (functionPair N T) ∪ Set.range (c.coordinatePair hT x) from Or.inl ⟨_, rfl⟩))
        (Algebra.subset_adjoin (R := k)
          (show c.coordinatePair hT x i ∈
            Set.range (functionPair N T) ∪ Set.range (c.coordinatePair hT x) from Or.inr ⟨i, rfl⟩)))
        (ih _ hw' rfl) using 1
      refine Prod.ext rfl (funext fun V => LinearMap.ext fun t => ?_)
      refine (c.app_add (((isVectorField_coordinateField hT x i).mulOn_mul
        (v.1 ⟨T, le_rfl⟩ (x.coord i))).restrict V.2) (hw'.restrict V.2) t).trans ?_
      congr 1
      refine Eq.trans ?_ (c.app_mulOn (restrictSections X V.2 (v.1 ⟨T, le_rfl⟩ (x.coord i)))
        ((isVectorField_coordinateField hT x i).restrict V.2) t)
      congr 2
      rw [map_mul]
      congr 1
      refine Subtype.ext (funext fun W => LinearMap.ext fun r => ?_)
      change restrictSections X _ _ * r = restrictSections X W.2 (restrictSections X V.2 _) * r
      rw [restrictSections_restrictSections]
  refine hsum Finset.univ v hv ((hv.eq_sum hT x le_rfl).trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [restrictSections_self]
  rfl

include hT in
omit [CharZero k] in
/-- The commutation of a coordinate field with a function, as pairs. -/
theorem coordinatePair_mul_functionPair (i : Fin n) (a : Γ(X.left, T)) :
    c.coordinatePair hT x i * functionPair N T a =
      functionPair N T a * c.coordinatePair hT x i + functionPair N T (x.deriv i a) := by
  refine Prod.ext (differentialOperatorsOn_ext hT (LinearMap.ext fun r => ?_))
    (funext fun V => LinearMap.ext fun s => ?_)
  · change (coordinateField hT x i).1 ⟨T, le_rfl⟩ (restrictSections X le_rfl a * r) =
      restrictSections X le_rfl a * (coordinateField hT x i).1 ⟨T, le_rfl⟩ r +
        restrictSections X le_rfl (x.deriv i a) * r
    erw [isVectorField_coordinateField hT x i, restrictSections_self, restrictSections_self,
      coordinateField_apply hT x i a]
    ring
  · change c.app V.1 (restrictOperators X V.2 (coordinateField hT x i))
        ((isVectorField_coordinateField hT x i).restrict V.2) (restrictSections X V.2 a • s) =
      restrictSections X V.2 a • c.app V.1 (restrictOperators X V.2 (coordinateField hT x i))
        ((isVectorField_coordinateField hT x i).restrict V.2) s +
        restrictSections X V.2 (x.deriv i a) • s
    rw [c.leibniz, add_comm, ← coordinateField_apply hT x i a,
      (coordinateField hT x i).2.1 ⟨T, le_rfl⟩ V V.2 a]
    rfl

include hT in
omit [CharZero k] in
/-- The pairs of the coordinate fields commute. -/
theorem coordinatePair_commute (i j : Fin n) :
    c.coordinatePair hT x i * c.coordinatePair hT x j =
      c.coordinatePair hT x j * c.coordinatePair hT x i := by
  refine Prod.ext (coordinateField_commute hT x i j) (funext fun V => LinearMap.ext fun s => ?_)
  have h := c.flat ((isVectorField_coordinateField hT x i).restrict V.2)
    ((isVectorField_coordinateField hT x j).restrict V.2) s
  refine sub_eq_zero.1
    ((h.trans (c.app_congr _ (IsVectorField.zero V.1) ?_ s)).trans (c.app_zero s))
  rw [← map_mul, ← map_mul, coordinateField_commute hT x i j]
  exact sub_self (restrictOperators X V.2 (coordinateField hT x j * coordinateField hT x i))

include hT x in
/-- In coordinates a pair is determined by its operator. -/
theorem eq_zero_of_fst_eq_zero {z : Pairs N T} (hz : z ∈ c.pairs T) (h : z.1 = 0) : z = 0 := by
  let π : Pairs N T →ₐ[k] differentialOperatorsOn X T := AlgHom.fst k _ _
  have hπ : Function.Injective (π ∘ functionPair N T) := fun a b hab => by
    have h1 := congrArg (fun P : differentialOperatorsOn X T => P.1 ⟨T, le_rfl⟩ 1) hab
    change restrictSections X le_rfl a * 1 = restrictSections X le_rfl b * 1 at h1
    rwa [restrictSections_self, restrictSections_self, mul_one, mul_one] at h1
  have hz' := c.pairs_le_adjoin hT x hz
  have hker := IsCoordinateSystem.eq_zero_of_map_eq_zero (B := Pairs N T)
    (C := differentialOperatorsOn X T) (isCoordinateSystem x) (functionPair N T)
    (c.coordinatePair hT x)
  have h0 := hker (c.coordinatePair_mul_functionPair hT x) (c.coordinatePair_commute hT x) π hπ hz'
    (show π z = 0 from h)
  exact h0

include hT x in
/-- In coordinates every operator is the first component of a pair. -/
theorem exists_pair (P : differentialOperatorsOn X T) : ∃ z ∈ c.pairs T, z.1 = P := by
  obtain ⟨m, hm⟩ := (evalOperators X hT.isCompact P).2
  have hP := (isCoordinateSystem x).mem_adjoin hm
  let ev : Pairs N T →ₐ[k] Module.End k Γ(X.left, T) :=
    ((Pi.evalAlgHom k (fun V : {V : X.left.Opens // V ≤ T} => Module.End k Γ(X.left, V.1))
      ⟨T, le_rfl⟩).comp (differentialOperatorsOn X T).val).comp (AlgHom.fst k _ _)
  have hle : Algebra.adjoin k (Set.range (Algebra.lsmul k k Γ(X.left, T) :
        Γ(X.left, T) → Module.End k Γ(X.left, T)) ∪
      Set.range fun i => ((x.deriv i : Γ(X.left, T) →ₗ[k] Γ(X.left, T)) :
        Module.End k Γ(X.left, T))) ≤ (c.pairs T).map ev := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨_, c.functionPair_mem a, LinearMap.ext fun r => ?_⟩
      change restrictSections X le_rfl a * r = a * r
      rw [restrictSections_self]
    · exact ⟨_, c.fieldPair_mem (isVectorField_coordinateField hT x i),
        LinearMap.ext fun r => coordinateField_apply hT x i r⟩
  obtain ⟨z, hz, hze⟩ := hle hP
  exact ⟨z, hz, differentialOperatorsOn_ext hT hze⟩

end Coordinates

section Smooth

variable [CharZero k] [Smooth X.hom]

/-- A pair is determined by its operator. -/
theorem snd_eq_of_fst_eq {W : X.left.Opens} {z z' : Pairs N W} (hz : z ∈ c.pairs W)
    (hz' : z' ∈ c.pairs W) (h : z.1 = z'.1) (V : {V : X.left.Opens // V ≤ W}) (s : Γ(N, V.1)) :
    z.2 V s = z'.2 V s := by
  refine sections_ext fun p hp => ?_
  obtain ⟨T, hTV, hpT, hT, n, ⟨x⟩⟩ := exists_coordinates_le X hp
  refine ⟨T, hTV, hpT, ?_⟩
  rw [c.pairs_natural hz V ⟨T, hTV.trans V.2⟩, c.pairs_natural hz' V ⟨T, hTV.trans V.2⟩]
  have h0 := c.eq_zero_of_fst_eq_zero hT x
    (add_mem (c.restrictPair_mem (hTV.trans V.2) hz)
      (mul_mem (Subalgebra.algebraMap_mem _ (-1 : k)) (c.restrictPair_mem (hTV.trans V.2) hz')))
    (by
      change restrictOperators X (hTV.trans V.2) z.1 +
        algebraMap k (differentialOperatorsOn X T) (-1) * restrictOperators X (hTV.trans V.2) z'.1 =
          0
      rw [h]
      refine Subtype.ext (funext fun V => LinearMap.ext fun r => ?_)
      change (z'.1.1 ⟨V.1, _⟩) r +
        algebraMap k (Module.End k Γ(X.left, V.1)) (-1) ((z'.1.1 ⟨V.1, _⟩) r) = 0
      rw [Module.algebraMap_end_apply, neg_one_smul, add_neg_cancel])
  have h1 := congr(($h0).2 ⟨T, le_rfl⟩ (N.res hTV s))
  change z.2 ⟨T, _⟩ (N.res hTV s) + (-1 : k) • z'.2 ⟨T, _⟩ (N.res hTV s) = 0 at h1
  rw [neg_one_smul, add_neg_eq_zero] at h1
  exact h1

/-- The sections that an operator may send a section to. -/
def IsAct {W : X.left.Opens} (P : differentialOperatorsOn X W) (s t : Γ(N, W)) : Prop :=
  ∀ (T : X.left.Opens) (h : T ≤ W) (z : Pairs N T), z ∈ c.pairs T →
    z.1 = restrictOperators X h P → N.res h t = z.2 ⟨T, le_rfl⟩ (N.res h s)

/-- An operator sends a section to exactly one section. -/
theorem existsUnique_isAct {W : X.left.Opens} (P : differentialOperatorsOn X W) (s : Γ(N, W)) :
    ∃! t, c.IsAct P s t := by
  choose T hTW hxT hT n x using fun p : W => exists_coordinates_le X p.2
  choose z hz hzP using fun p => c.exists_pair (hT p) (x p).some (restrictOperators X (hTW p) P)
  let F : TopCat.Sheaf Ab.{u} X.left := ⟨N.presheaf, N.isSheaf⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' T W
    (fun p => homOfLE (hTW p)) (fun p hp => Opens.mem_iSup.2 ⟨⟨p, hp⟩, hxT ⟨p, hp⟩⟩)
    (fun p => (z p).2 ⟨T p, le_rfl⟩ (N.res (hTW p) s)) fun p q => by
      change N.res (inf_le_left : T p ⊓ T q ≤ T p) ((z p).2 ⟨T p, le_rfl⟩ (N.res (hTW p) s)) =
        N.res (inf_le_right : T p ⊓ T q ≤ T q) ((z q).2 ⟨T q, le_rfl⟩ (N.res (hTW q) s))
      rw [c.pairs_natural (hz p) ⟨T p, le_rfl⟩ ⟨T p ⊓ T q, inf_le_left⟩ inf_le_left,
        c.pairs_natural (hz q) ⟨T q, le_rfl⟩ ⟨T p ⊓ T q, inf_le_right⟩ inf_le_right,
        res_res, res_res]
      exact c.snd_eq_of_fst_eq (c.restrictPair_mem inf_le_left (hz p))
        (c.restrictPair_mem inf_le_right (hz q))
        (by
          change restrictOperators X inf_le_left (z p).1 = restrictOperators X inf_le_right (z q).1
          rw [hzP, hzP]
          rfl)
        ⟨T p ⊓ T q, le_rfl⟩ _
  have hloc : ∀ p, N.res (hTW p) t = (z p).2 ⟨T p, le_rfl⟩ (N.res (hTW p) s) := ht
  refine ⟨t, fun T' hT' z' hz' hz'P => sections_ext fun p hp => ?_, fun t' ht' => ?_⟩
  · refine ⟨T' ⊓ T ⟨p, hT' hp⟩, inf_le_left, ⟨hp, hxT _⟩, ?_⟩
    rw [res_res, c.pairs_natural hz' ⟨T', le_rfl⟩ ⟨T' ⊓ T ⟨p, hT' hp⟩, inf_le_left⟩ inf_le_left,
      res_res, ← res_res (hTW ⟨p, hT' hp⟩) inf_le_right, hloc,
      c.pairs_natural (hz _) ⟨T ⟨p, hT' hp⟩, le_rfl⟩ ⟨T' ⊓ T ⟨p, hT' hp⟩, inf_le_right⟩
        inf_le_right, res_res]
    exact c.snd_eq_of_fst_eq (c.restrictPair_mem inf_le_right (hz _))
      (c.restrictPair_mem inf_le_left hz')
      (by
        change restrictOperators X inf_le_right (z _).1 = restrictOperators X inf_le_left z'.1
        rw [hzP, hz'P]
        rfl)
      ⟨_, le_rfl⟩ _
  · refine sections_ext fun p hp => ⟨T ⟨p, hp⟩, hTW _, hxT _, ?_⟩
    rw [hloc, ht' _ _ _ (hz _) (hzP _)]

/-- The value of an operator on a section. -/
def act {W : X.left.Opens} (P : differentialOperatorsOn X W) (s : Γ(N, W)) : Γ(N, W) :=
  (c.existsUnique_isAct P s).choose

/-- The value is the one of every pair. -/
theorem act_eq {W : X.left.Opens} {z : Pairs N W} (hz : z ∈ c.pairs W) (s : Γ(N, W)) :
    c.act z.1 s = z.2 ⟨W, le_rfl⟩ s := by
  have h := (c.existsUnique_isAct z.1 s).choose_spec.1 W le_rfl z hz rfl
  rwa [res_self, res_self] at h

/-- Operators act compatibly with restriction. -/
theorem res_act {W W' : X.left.Opens} (h : W' ≤ W) (P : differentialOperatorsOn X W)
    (s : Γ(N, W)) : N.res h (c.act P s) = c.act (restrictOperators X h P) (N.res h s) := by
  refine (c.existsUnique_isAct _ _).unique (fun T hT z hz hzP => ?_)
    (c.existsUnique_isAct _ _).choose_spec.1
  rw [res_res, res_res]
  exact (c.existsUnique_isAct P s).choose_spec.1 T (hT.trans h) z hz hzP

/-- An identity between values of operators holds if it does where the operators are in the
algebra of pairs. -/
theorem ext_of_pairs {W : X.left.Opens} {t t' : Γ(N, W)} (P : Fin 2 → differentialOperatorsOn X W)
    (h : ∀ (T : X.left.Opens) (hT : T ≤ W) (z : Fin 2 → Pairs N T), (∀ i, z i ∈ c.pairs T) →
      (∀ i, (z i).1 = restrictOperators X hT (P i)) → N.res hT t = N.res hT t') : t = t' := by
  refine sections_ext fun p hp => ?_
  obtain ⟨T, hTW, hpT, hT, n, ⟨x⟩⟩ := exists_coordinates_le X hp
  choose z hz hzP using fun i => c.exists_pair hT x (restrictOperators X hTW (P i))
  exact ⟨T, hTW, hpT, h T hTW z hz hzP⟩

/-- Products of operators act by composition. -/
theorem act_mul {W : X.left.Opens} (P Q : differentialOperatorsOn X W) (s : Γ(N, W)) :
    c.act (P * Q) s = c.act P (c.act Q s) :=
  c.ext_of_pairs ![P, Q] fun T hT z hz hzP => by
    have h0 : (z 0).1 = restrictOperators X hT P := hzP 0
    have h1 : (z 1).1 = restrictOperators X hT Q := hzP 1
    rw [c.res_act, c.res_act, c.res_act, map_mul, ← h0, ← h1]
    refine (c.act_eq (mul_mem (hz 0) (hz 1)) _).trans ?_
    rw [c.act_eq (hz 1), c.act_eq (hz 0)]
    rfl

/-- An operator acts additively. -/
theorem act_add {W : X.left.Opens} (P : differentialOperatorsOn X W) (s t : Γ(N, W)) :
    c.act P (s + t) = c.act P s + c.act P t :=
  c.ext_of_pairs ![P, P] fun T hT z hz hzP => by
    have h0 : (z 0).1 = restrictOperators X hT P := hzP 0
    have e : ∀ a b : Γ(N, W), N.res hT (a + b) = N.res hT a + N.res hT b :=
      map_add (N.presheaf.map (homOfLE hT).op).hom
    rw [e, c.res_act, c.res_act, c.res_act, ← h0, c.act_eq (hz 0), c.act_eq (hz 0),
      c.act_eq (hz 0), e, map_add]

/-- Sums of operators act by sums. -/
theorem add_act {W : X.left.Opens} (P Q : differentialOperatorsOn X W) (s : Γ(N, W)) :
    c.act (P + Q) s = c.act P s + c.act Q s :=
  c.ext_of_pairs ![P, Q] fun T hT z hz hzP => by
    have h0 : (z 0).1 = restrictOperators X hT P := hzP 0
    have h1 : (z 1).1 = restrictOperators X hT Q := hzP 1
    have e : ∀ a b : Γ(N, W), N.res hT (a + b) = N.res hT a + N.res hT b :=
      map_add (N.presheaf.map (homOfLE hT).op).hom
    rw [e, c.res_act, c.res_act, c.res_act, map_add, ← h0, ← h1]
    refine (c.act_eq (add_mem (hz 0) (hz 1)) _).trans ?_
    rw [c.act_eq (hz 0), c.act_eq (hz 1)]
    rfl

/-- The module of sections over the operators. -/
@[implicit_reducible]
def actModule (W : X.left.Opens) :
    Module ((differentialOperatorSheaf X).obj.obj (op W)) Γ(N, W) where
  smul := c.act
  one_smul s := (c.act_eq (one_mem _) s :)
  mul_smul := c.act_mul
  smul_zero P := left_eq_add.1 (((congrArg (c.act P) (add_zero 0)).symm.trans
    (c.act_add P 0 0)) : c.act P 0 = _)
  smul_add := c.act_add
  add_smul := c.add_act
  zero_smul s := (c.act_eq (zero_mem _) s :)

/-- Functions act as before. -/
theorem act_mulOn {W : X.left.Opens} (a : Γ(X.left, W)) (s : Γ(N, W)) :
    c.act (mulOn X W a) s = a • s :=
  (c.act_eq (c.functionPair_mem a) s).trans (by rw [functionPair_snd, restrictSections_self])

/-- Vector fields act by the connection. -/
theorem act_vectorField {W : X.left.Opens} {v : differentialOperatorsOn X W}
    (hv : IsVectorField v) (s : Γ(N, W)) : c.act v s = c.app W v hv s :=
  c.act_eq (c.fieldPair_mem hv) s

/-- The sheaf of left D-modules of a flat connection. -/
def toDModule : SheafOfModules.{u} (differentialOperatorSheaf X) where
  val :=
    letI : ∀ W : X.left.Opensᵒᵖ,
        Module ((differentialOperatorSheaf X).obj.obj W) (N.presheaf.obj W) :=
      fun W => c.actModule W.unop
    PresheafOfModules.ofPresheaf N.presheaf fun {_ _} i P s => c.res_act i.unop.le P s
  isSheaf := N.isSheaf

/-- The underlying module of the D-module is the module. -/
def forgetIso : (forgetAction X).obj c.toDModule ≅ N where
  hom := homOfSections (fun W => AddMonoidHom.id Γ(N, W)) (fun _ _ => rfl)
    fun _ r s => c.act_mulOn r s
  inv := homOfSections (fun W => AddMonoidHom.id Γ(N, W)) (fun _ _ => rfl)
    fun _ r s => (c.act_mulOn r s).symm
  hom_inv_id := hom_ext _ _ fun _ => rfl
  inv_hom_id := hom_ext _ _ fun _ => rfl

section Map

variable {N' : X.left.Modules} (c' : FlatConnection N') (φ : N ⟶ N')
  (hφ : ∀ (W : X.left.Opens) (v : differentialOperatorsOn X W) (hv : IsVectorField v)
    (s : Γ(N, W)), φ.app W (c.app W v hv s) = c'.app W v hv (φ.app W s))

include hφ in
omit [CharZero k] [Smooth X.hom] in
/-- A horizontal map carries pairs to pairs with the same operator. -/
theorem exists_pair_map {W : X.left.Opens} {z : Pairs N W} (hz : z ∈ c.pairs W) :
    ∃ z' ∈ c'.pairs W, z'.1 = z.1 ∧ ∀ (V : {V : X.left.Opens // V ≤ W}) (s : Γ(N, V.1)),
      φ.app V.1 (z.2 V s) = z'.2 V (φ.app V.1 s) := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨⟨v, hv⟩, rfl⟩
    · exact ⟨_, c'.functionPair_mem a, rfl, fun V s => φ.app_smul _ s⟩
    · exact ⟨_, c'.fieldPair_mem hv, rfl, fun V s => hφ _ _ _ s⟩
  | algebraMap r =>
    exact ⟨_, Subalgebra.algebraMap_mem _ r, rfl, fun V s => φ.app_smul _ s⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha', ea, ea'⟩ := ha
    obtain ⟨b', hb', eb, eb'⟩ := hb
    refine ⟨_, add_mem ha' hb', congrArg₂ (· + ·) ea eb, fun V s => ?_⟩
    exact (map_add (φ.app V.1).hom _ _).trans (congrArg₂ (· + ·) (ea' V s) (eb' V s))
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha', ea, ea'⟩ := ha
    obtain ⟨b', hb', eb, eb'⟩ := hb
    refine ⟨_, mul_mem ha' hb', congrArg₂ (· * ·) ea eb, fun V s => ?_⟩
    exact (ea' V _).trans (congrArg (a'.2 V) (eb' V s))

include hφ in
/-- A horizontal map commutes with operators. -/
theorem map_act {W : X.left.Opens} (P : differentialOperatorsOn X W) (s : Γ(N, W)) :
    φ.app W (c.act P s) = c'.act P (φ.app W s) := by
  refine sections_ext fun p hp => ?_
  obtain ⟨T, hTW, hpT, hT, n, ⟨x⟩⟩ := exists_coordinates_le X hp
  obtain ⟨z, hz, hzP⟩ := c.exists_pair hT x (restrictOperators X hTW P)
  obtain ⟨z', hz', he, he'⟩ := c.exists_pair_map c' φ hφ hz
  refine ⟨T, hTW, hpT, ?_⟩
  rw [c'.res_act, res_app, res_app, c.res_act, ← hzP, c.act_eq hz, ← he,
    c'.act_eq hz']
  exact he' ⟨T, le_rfl⟩ _

/-- A horizontal map of modules as a map of D-modules. -/
def mapDModule : c.toDModule ⟶ c'.toDModule :=
  ⟨PresheafOfModules.homMk φ.mapPresheaf fun _ P s => c.map_act c' φ hφ P s⟩

/-- The map of D-modules is the given map of modules. -/
theorem forget_map_mapDModule :
    (forgetAction X).map (c.mapDModule c' φ hφ) ≫ c'.forgetIso.hom = c.forgetIso.hom ≫ φ :=
  hom_ext _ _ fun _ => rfl

end Map

end Smooth

end FlatConnection

end DerivedGeometry
