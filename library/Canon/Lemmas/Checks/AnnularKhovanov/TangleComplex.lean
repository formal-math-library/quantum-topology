/-
The complex of a tangle diagram built from its own resolutions.
-/
import Canon.Lemmas.Checks.AnnularKhovanov.TangleResolution
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The sutured Khovanov complex of a tangle diagram

Grigsby and Ni define the sutured Khovanov homology of a balanced tangle by a cube of resolutions
of its diagram in the square.  A resolution that backtracks has the space `V = 0`; any
other has the exterior algebra, over the field with two elements, of the span of all components
modulo the span of the arcs.  A merge identifies two components; a split multiplies a preimage under
this identification by the sum of the two new components.

This file writes this complex down.  That its homology is the part of `KhovanovB.tangleSKhPiece` is
proved in `Canon/Lemmas/Checks/AnnularKhovanov/TangleClosure.lean`.

## Main results

* `Checks.TangleComplex.Chains`, `Checks.TangleComplex.boundary`: the complex.
* `Checks.TangleComplex.homologyPiece`: its homology, degree by degree.
* `Checks.TangleComplex.exists_splitMap`: the map of a split does not depend on the preimage.
-/

noncomputable section

namespace Checks.TangleComplex

open TangleB Function

variable {a b n : ℕ}

/-- The space `Z` of the resolution `s`: the span of all components modulo the span of the arcs. -/
abbrev CircleSpace (D : TangleB.PD a b) (s : D.State) : Type :=
  (Component D s →₀ ZMod 2) ⧸
    Submodule.span (ZMod 2) ((fun T => Finsupp.single T (1 : ZMod 2)) '' {T | IsArc T})

/-- The space `V` of a resolution `s` that does not backtrack: the exterior algebra of `Z`. -/
abbrev Vertex (D : TangleB.PD a b) (s : D.State) : Type :=
  ExteriorAlgebra (ZMod 2) (CircleSpace D s)

/-- The class in `Z` of the component through a point. -/
def vec (D : TangleB.PD a b) (s : D.State) (x : Point D) : CircleSpace D s :=
  Submodule.Quotient.mk (Finsupp.single (component D s x) 1)

/-- The element of `V` given by the component through a point. -/
def gen (D : TangleB.PD a b) (s : D.State) (x : Point D) : Vertex D s :=
  ExteriorAlgebra.ι (ZMod 2) (vec D s x)

/-- The algebra map `m` sends the component of the resolution `s` through any point to the component
of `t` through this point.  If two components of `s` are merged in `t`, this is the projection that
identifies them, followed by the identification of the quotient with the algebra of `t`. -/
def IsMergeMap (D : TangleB.PD a b) (s t : D.State)
    (m : Vertex D s →ₐ[ZMod 2] Vertex D t) : Prop :=
  ∀ x, m (gen D s x) = gen D t x

/-- The end `k` of a strand at the crossing `c`.  In both resolutions of the crossing the ends `0`
and `2` lie on the two arcs that replace it. -/
abbrev strand (D : TangleB.PD a b) (c : D.Crossing) (k : ZMod 4) : Point D :=
  Sum.inl (Sum.inl (c, k))

/-- `F` is the map of Grigsby and Ni from the resolution `s` to its immediate successor, in which
the crossing `c` gets the `1`-resolution.  If the two arcs at `c` lie on different components of
`s`, these are merged, and `F` is the map that identifies them.  Otherwise a component is split, and
`F` multiplies any preimage, under the map that identifies the two new components, by their sum. -/
def IsEdgeMap (D : TangleB.PD a b) (s : D.State) (c : D.Crossing)
    (F : Vertex D s →ₗ[ZMod 2] Vertex D (update s c true)) : Prop :=
  (component D s (strand D c 0) ≠ component D s (strand D c 2) →
    ∃ m, IsMergeMap D s (update s c true) m ∧ F = m.toLinearMap) ∧
  (component D s (strand D c 0) = component D s (strand D c 2) →
    ∃ m, IsMergeMap D (update s c true) s m ∧ ∀ a, F (m a) =
      (gen D (update s c true) (strand D c 0) + gen D (update s c true) (strand D c 2)) * a)

/-- The map `F` from a resolution to an immediate successor.  If neither backtracks there is exactly
one map with the property `IsEdgeMap`. -/
def edgeMap (D : TangleB.PD a b) (s : D.State) (c : D.Crossing) :
    Vertex D s →ₗ[ZMod 2] Vertex D (update s c true) :=
  Classical.epsilon (IsEdgeMap D s c)

/-- The chains of the complex `CKh` of a tangle diagram: the sum of the spaces `V` over the
resolutions, those that backtrack having `V = 0`. -/
abbrev Chains (D : TangleB.PD a b) : Type :=
  (s : {s : D.State // ¬ Backtracks D s}) → Vertex D s.1

open Classical in
/-- The boundary map of the complex of a tangle diagram: the sum of the maps `F` from each
resolution to its immediate successors, `F` being zero if one of the two backtracks. -/
def boundary (D : TangleB.PD a b) : Chains D →ₗ[ZMod 2] Chains D :=
  ∑ s : {s : D.State // ¬ Backtracks D s}, ∑ c : D.Crossing,
    if h : s.1 c = false ∧ ¬ Backtracks D (update s.1 c true) then
      LinearMap.single (ZMod 2) (fun s : {s : D.State // ¬ Backtracks D s} => Vertex D s.1)
        ⟨update s.1 c true, h.2⟩ ∘ₗ edgeMap D s.1 c ∘ₗ LinearMap.proj s
    else 0

/-- The chains of homological degree `i` and quantum degree `j`, for a diagram with `p` positive and
`q` negative crossings: an `m`-fold wedge at a resolution with `r` crossings `1`-resolved and `k`
components has the degrees `r - q` and `k - 2 m + r + p - 2 q`, as if the arcs were circles labelled
`v₊`. -/
def chainPiece (D : TangleB.PD a b) (p q : ℕ) (i j : ℤ) : Submodule (ZMod 2) (Chains D) :=
  Submodule.pi Set.univ fun s => ⨆ (m : ℕ) (_ :
    ((Finset.univ.filter fun c => s.1 c = true).card : ℤ) - q = i ∧
      (Nat.card (Component D s.1) : ℤ) - 2 * m + (Finset.univ.filter fun c => s.1 c = true).card +
        p - 2 * q = j), ⋀[ZMod 2]^m (CircleSpace D s.1)

/-- The homology of the complex of a tangle diagram. -/
abbrev Homology (D : TangleB.PD a b) : Type :=
  ↥(LinearMap.ker (boundary D)) ⧸
    (LinearMap.range (boundary D)).submoduleOf (LinearMap.ker (boundary D))

/-- The classes of the cycles of homological degree `i` and quantum degree `j`. -/
def homologyPiece (D : TangleB.PD a b) (p q : ℕ) (i j : ℤ) : Submodule (ZMod 2) (Homology D) :=
  ((chainPiece D p q i j).submoduleOf (LinearMap.ker (boundary D))).map (Submodule.mkQ _)

open Classical in
/-- The free module on a type modulo the span of a part of its basis has the other basis vectors
as a basis. -/
def quotientBasis {R α : Type*} [CommRing R] (S : Set α) :
    Module.Basis {a // a ∉ S} R
      ((α →₀ R) ⧸ Submodule.span R ((fun a => Finsupp.single a (1 : R)) '' S)) :=
  Module.Basis.ofRepr <| LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (Finsupp.linearCombination R fun a =>
        if h : a ∉ S then Finsupp.single (⟨a, h⟩ : {a // a ∉ S}) (1 : R) else 0)
      (Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        simp [ha])))
    (Finsupp.linearCombination R fun a => Submodule.Quotient.mk (Finsupp.single a.1 1))
    (by
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      simp [a.2])
    (by
      refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_)
      by_cases h : a ∈ S
      · have h0 : (Submodule.Quotient.mk (Finsupp.single a 1) : (α →₀ R) ⧸
            Submodule.span R ((fun a => Finsupp.single a (1 : R)) '' S)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨a, h, rfl⟩)
        simp [h0]
      · simp [h])

/-- The basis vectors of the quotient are the classes of those that are left. -/
theorem quotientBasis_apply {R α : Type*} [CommRing R] (S : Set α) (a : {a // a ∉ S}) :
    quotientBasis (R := R) S a = Submodule.Quotient.mk (Finsupp.single a.1 1) := by
  rw [Module.Basis.apply_eq_iff]
  simp [quotientBasis, a.2]

/-- The maps of exterior algebras that follow the components are unique. -/
theorem IsMergeMap.unique {D : TangleB.PD a b} {s t : D.State}
    {m m' : Vertex D s →ₐ[ZMod 2] Vertex D t} (h : IsMergeMap D s t m)
    (h' : IsMergeMap D s t m') : m = m' := by
  refine ExteriorAlgebra.hom_ext (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun T =>
    LinearMap.ext_ring ?_))
  induction T using Quotient.ind with | _ x
  exact (h x).trans (h' x).symm

/-- The maps of exterior algebras that follow the components are surjective. -/
theorem IsMergeMap.surjective {D : TangleB.PD a b} {s t : D.State}
    {m : Vertex D s →ₐ[ZMod 2] Vertex D t} (h : IsMergeMap D s t m) : Surjective m := by
  have hι : ∀ v : CircleSpace D t, ExteriorAlgebra.ι (ZMod 2) v ∈ m.range := by
    intro v
    induction v using Submodule.Quotient.induction_on with | H v
    induction v using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero]
      exact zero_mem _
    | add v w hv hw =>
      rw [Submodule.Quotient.mk_add, map_add]
      exact add_mem hv hw
    | single T r =>
      induction T using Quotient.ind with | _ x
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul, map_smul]
      exact Subalgebra.smul_mem m.range ⟨gen D s x, h x⟩ r
  intro v
  induction v using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap _ _ r, m.commutes r⟩
  | ι v => exact hι v
  | mul v w hv hw =>
    obtain ⟨v, rfl⟩ := hv
    obtain ⟨w, rfl⟩ := hw
    exact ⟨v * w, map_mul m v w⟩
  | add v w hv hw =>
    obtain ⟨v, rfl⟩ := hv
    obtain ⟨w, rfl⟩ := hw
    exact ⟨v + w, map_add m v w⟩

/-- If the components of one resolution are unions of those of another, there is a map of exterior
algebras that follows the components. -/
theorem exists_isMergeMap {D : TangleB.PD a b} {s t : D.State}
    (h : ∀ x y, component D s x = component D s y → component D t x = component D t y) :
    ∃ f : CircleSpace D s →ₗ[ZMod 2] CircleSpace D t, (∀ x, f (vec D s x) = vec D t x) ∧
      IsMergeMap D s t (ExteriorAlgebra.map f) := by
  obtain ⟨g, hg⟩ : ∃ g : Component D s → Component D t,
      ∀ x, g (component D s x) = component D t x :=
    ⟨Quotient.lift (component D t) fun x y hxy => h x y (Quotient.sound hxy), fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : CircleSpace D s →ₗ[ZMod 2] CircleSpace D t,
      ∀ x, f (vec D s x) = vec D t x := by
    refine ⟨Submodule.mapQ _ _ (Finsupp.lmapDomain (ZMod 2) (ZMod 2) g)
      (Submodule.span_le.2 ?_), fun x => ?_⟩
    · rintro _ ⟨T, ⟨p, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨component D t (endPoint D p), ⟨p, rfl⟩, ?_⟩
      simp [hg]
    · simp [vec, hg]
  exact ⟨f, hf, fun x => by rw [gen, ExteriorAlgebra.map_apply_ι, hf, gen]⟩

/-- If two components of the resolution `t` are identified to give the resolution `s`, multiplying
a preimage by the sum of the two does not depend on the preimage. -/
theorem exists_splitMap {D : TangleB.PD a b} {s t : D.State} {p q : Point D}
    (h1 : ∀ x y, component D t x = component D t y → component D s x = component D s y)
    (h2 : ∀ x y, component D s x = component D s y → component D t x = component D t y ∨
      (component D t x = component D t p ∨ component D t x = component D t q) ∧
      (component D t y = component D t p ∨ component D t y = component D t q)) :
    ∃ (m : Vertex D t →ₐ[ZMod 2] Vertex D s) (F : Vertex D s →ₗ[ZMod 2] Vertex D t),
      IsMergeMap D t s m ∧ ∀ a, F (m a) = (gen D t p + gen D t q) * a := by
  classical
  obtain ⟨f, hf, hm⟩ := exists_isMergeMap h1
  -- a map of components in the other direction that keeps the arcs
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Component D s → Component D t,
      (∀ x, ∃ y, r (component D s x) = component D t y ∧ component D s x = component D s y) ∧
      ∀ T, IsArc T → IsArc (r T) := by
    refine ⟨fun T => if h : IsArc T then component D t (endPoint D h.choose)
      else component D t T.out, fun x => ?_, fun T hT => ?_⟩
    · by_cases h : IsArc (component D s x)
      · exact ⟨_, dif_pos h, h.choose_spec.symm⟩
      · exact ⟨_, dif_neg h, (Quotient.out_eq _).symm⟩
    · simp only [dif_pos hT]
      exact ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CircleSpace D s →ₗ[ZMod 2] CircleSpace D t, ∀ x, ∃ y,
      ρ (vec D s x) = vec D t y ∧ component D s x = component D s y := by
    refine ⟨Submodule.mapQ _ _ (Finsupp.lmapDomain (ZMod 2) (ZMod 2) r)
      (Submodule.span_le.2 ?_), fun x => ?_⟩
    · rintro _ ⟨T, hT, rfl⟩
      refine Submodule.subset_span ⟨r T, hr2 T hT, ?_⟩
      simp
    · obtain ⟨y, hy, hxy⟩ := hr1 x
      exact ⟨y, by simp [vec, hy], hxy⟩
  have hδ : ∀ x, (gen D t p + gen D t q) * ExteriorAlgebra.ι (ZMod 2) (ρ (f (vec D t x))) =
      (gen D t p + gen D t q) * ExteriorAlgebra.ι (ZMod 2) (vec D t x) := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hρ x
    rw [hf, hy]
    have hsq : ∀ z, gen D t z * gen D t z = 0 := fun z => ExteriorAlgebra.ι_sq_zero _
    have hcomm : gen D t p * gen D t q = gen D t q * gen D t p := by
      have := ExteriorAlgebra.ι_add_mul_swap (R := ZMod 2) (vec D t p) (vec D t q)
      rwa [← ZModModule.sub_eq_add, sub_eq_zero] at this
    have hgen : ∀ {z w}, component D t z = component D t w → gen D t z = gen D t w := by
      intro z w h
      rw [gen, gen, vec, vec, h]
    change (gen D t p + gen D t q) * gen D t y = (gen D t p + gen D t q) * gen D t x
    rcases h2 x y hxy with h | ⟨hx | hx, hy | hy⟩
    · rw [hgen h]
    · rw [hgen hx, hgen hy]
    · rw [hgen hx, hgen hy, add_mul, add_mul, hsq, hsq, add_zero, zero_add, hcomm]
    · rw [hgen hx, hgen hy, add_mul, add_mul, hsq, hsq, add_zero, zero_add, hcomm]
    · rw [hgen hx, hgen hy]
  have hδ' : ∀ v : CircleSpace D t, (gen D t p + gen D t q) *
      ExteriorAlgebra.ι (ZMod 2) (ρ (f v)) =
        (gen D t p + gen D t q) * ExteriorAlgebra.ι (ZMod 2) v := by
    have : (LinearMap.mulLeft (ZMod 2) (gen D t p + gen D t q)) ∘ₗ ExteriorAlgebra.ι (ZMod 2) ∘ₗ
        ρ ∘ₗ f = (LinearMap.mulLeft (ZMod 2) (gen D t p + gen D t q)) ∘ₗ
          ExteriorAlgebra.ι (ZMod 2) := by
      refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun T => LinearMap.ext_ring ?_)
      induction T using Quotient.ind with | _ x
      exact hδ x
    exact fun v => LinearMap.congr_fun this v
  refine ⟨ExteriorAlgebra.map f, LinearMap.mulLeft (ZMod 2) (gen D t p + gen D t q) ∘ₗ
    (ExteriorAlgebra.map ρ).toLinearMap, hm, fun v => ?_⟩
  change (gen D t p + gen D t q) * ExteriorAlgebra.map ρ (ExteriorAlgebra.map f v) =
    (gen D t p + gen D t q) * v
  induction v using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [show ExteriorAlgebra.map f (algebraMap _ _ r) = algebraMap _ _ r from AlgHom.commutes _ r]
    rw [show ExteriorAlgebra.map ρ (algebraMap _ _ r) = algebraMap _ _ r from AlgHom.commutes _ r]
  | add v w hv hw => rw [map_add, map_add, mul_add, mul_add, hv, hw]
  | ι_mul v w hv =>
    have hcomm : (gen D t p + gen D t q) * ExteriorAlgebra.ι (ZMod 2) w =
        ExteriorAlgebra.ι (ZMod 2) w * (gen D t p + gen D t q) := by
      have := ExteriorAlgebra.ι_add_mul_swap (R := ZMod 2) (vec D t p + vec D t q) w
      rwa [← ZModModule.sub_eq_add, sub_eq_zero, map_add] at this
    change (gen D t p + gen D t q) * ExteriorAlgebra.map ρ (ExteriorAlgebra.map f
      (ExteriorAlgebra.ι (ZMod 2) w * v)) =
      (gen D t p + gen D t q) * (ExteriorAlgebra.ι (ZMod 2) w * v)
    rw [map_mul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ← mul_assoc,
      hδ', hcomm, mul_assoc, hv, ← mul_assoc, ← mul_assoc, hcomm]

/-- The circles of a resolution. -/
abbrev ClosedComponent (D : TangleB.PD a b) (s : D.State) : Type :=
  {T : Component D s // T ∉ {T | IsArc T}}

instance (D : TangleB.PD a b) (s : D.State) : Fintype (ClosedComponent D s) := Fintype.ofFinite _

instance (D : TangleB.PD a b) (s : D.State) : DecidableEq (ClosedComponent D s) :=
  Classical.decEq _

/-- The circles of a resolution are a basis of the space `Z`. -/
def circleSpaceBasis (D : TangleB.PD a b) (s : D.State) :
    Module.Basis (ClosedComponent D s) (ZMod 2) (CircleSpace D s) :=
  quotientBasis {T | IsArc T}

/-- An arc is zero in the exterior algebra. -/
theorem gen_eq_zero {D : TangleB.PD a b} {s : D.State} {x : Point D}
    (h : IsArc (component D s x)) : gen D s x = 0 := by
  have h0 : vec D s x = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨component D s x, h, rfl⟩)
  rw [gen, h0, map_zero]

end Checks.TangleComplex
