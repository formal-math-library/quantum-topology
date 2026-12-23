import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.Proper
import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.ProjectiveLine
import Mathlib.Analysis.Normed.Field.Basic

/-!
# The multiplicative group acts on the projective line over profinite sets

Let `K` be a totally disconnected normed field whose closed balls are compact. On the v-site of
profinite sets, the units act on the maps to the projective line over `K`. On the affine line and on
`∞` the action extends to all functions.
-/

open CategoryTheory Opposite Topology OnePoint AlgebraicGeometry.Perfectoid

namespace ComplementaryLemmas.ProfiniteVSite

section Pieces

variable {K : Type*}

/-- The affine line, for `i = 0`, and the point `∞`, for `i = 1`. -/
def linePiece (i : Fin 2) : Set (OnePoint K) := {x | x = ∞ ↔ i = 1}

lemma linePiece_zero : linePiece (K := K) 0 = {∞}ᶜ := Set.ext fun x => by simp [linePiece]

lemma linePiece_one : linePiece (K := K) 1 = {∞} := Set.ext fun x => by simp [linePiece]

lemma compl_linePiece (i : Fin 2) : (linePiece (K := K) i)ᶜ = linePiece i.rev := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (congrArg _ linePiece_zero).trans ((compl_compl _).trans linePiece_one.symm)
  · exact (congrArg _ linePiece_one).trans linePiece_zero.symm

lemma coe_mem_linePiece (x : K) : (x : OnePoint K) ∈ linePiece 0 :=
  iff_of_false (coe_ne_infty x) (by decide)

lemma infty_mem_linePiece : (∞ : OnePoint K) ∈ linePiece 1 := iff_of_true rfl rfl

lemma exists_mem_linePiece (x : OnePoint K) : ∃ i, x ∈ linePiece i := by
  induction x using OnePoint.rec with
  | infty => exact ⟨1, infty_mem_linePiece⟩
  | coe x => exact ⟨0, coe_mem_linePiece x⟩

lemma eq_of_mem_linePiece {i j : Fin 2} {x : OnePoint K} (hi : x ∈ linePiece i)
    (hj : x ∈ linePiece j) : i = j := by
  have h : i = 1 ↔ j = 1 := hi.symm.trans hj
  omega

end Pieces

section NormedField

variable {K : Type*} [NormedField K]

lemma isLocallyClosed_linePiece (i : Fin 2) : IsLocallyClosed (linePiece (K := K) i) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact linePiece_zero (K := K) ▸ isOpen_compl_singleton.isLocallyClosed
  · exact linePiece_one (K := K) ▸ isClosed_singleton.isLocallyClosed

lemma scale_mem_linePiece (r : K) {i : Fin 2} {x : OnePoint K} (hx : x ∈ linePiece i) :
    scale r x ∈ linePiece i := by
  induction x using OnePoint.rec with
  | infty => exact hx
  | coe x =>
    rw [eq_of_mem_linePiece hx (coe_mem_linePiece x)]
    exact coe_mem_linePiece (r * x)

/-- On the affine line and at `∞` the product is continuous for all functions. -/
lemma continuous_scale_of_mem {T : Type*} [TopologicalSpace T] {i : Fin 2} {r : T → K}
    {x : T → OnePoint K} (hr : Continuous r) (hx : Continuous x) (h : ∀ t, x t ∈ linePiece i) :
    Continuous fun t => scale (r t) (x t) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · choose y hy using fun t => ne_infty_iff_exists.1 (mt (h t).1 (by decide))
    have hy' : Continuous y := isOpenEmbedding_coe.isEmbedding.continuous_iff.2
      (hx.congr fun t => (hy t).symm)
    exact (continuous_coe.comp (hr.mul hy')).congr fun t => by rw [← hy t]; rfl
  · exact continuous_const.congr fun t => by rw [(h t).2 rfl]; rfl

/-- The fixed points of a scaling are `0` and `∞`. -/
lemma scale_eq_self_iff {t : K} (ht : t ≠ 1) (x : OnePoint K) :
    scale t x = x ↔ x = (0 : K) ∨ x = ∞ := by
  induction x using OnePoint.rec with
  | infty => exact iff_of_true rfl (Or.inr rfl)
  | coe x =>
    have h : scale t (x : OnePoint K) = ((t * x : K) : OnePoint K) := rfl
    rw [h, coe_eq_coe, coe_eq_coe, or_iff_left (coe_ne_infty x)]
    exact ⟨fun hx => by_contra fun hx' => ht ((mul_eq_right₀ hx').1 hx), by rintro rfl; simp⟩

/-- The points `0` and `∞` are fixed by all scalings. -/
lemma scale_of_fixed (r : K) {x : OnePoint K} (hx : x = (0 : K) ∨ x = ∞) : scale r x = x := by
  obtain rfl | rfl := hx
  · exact congrArg _ (mul_zero r)
  · rfl

/-- The inverse exchanges the two points fixed by all scalings. -/
lemma inverse_fixed {x : OnePoint K} (hx : x = (0 : K) ∨ x = ∞) :
    inverse x = (0 : K) ∨ inverse x = ∞ := by
  obtain rfl | rfl := hx
  · exact Or.inr inverse_zero
  · exact Or.inl rfl

end NormedField

section Functions

variable {K : Type} [NontriviallyNormedField K] {T : Profinite.{0}}

/-- The value of a function. -/
def ringValue (r : (perfdData K).ring.obj (op T)) (t : T) : K := DFunLike.coe (F := C(T, K)) r t

lemma continuous_ringValue (r : (perfdData K).ring.obj (op T)) : Continuous (ringValue r) :=
  map_continuous (F := C(T, K)) r

lemma ringValue_unit_ne_zero (u : ((perfdData K).ring.obj (op T))ˣ) (t : T) :
    ringValue u.1 t ≠ 0 := fun h => by
  have h' : ringValue u.1 t * ringValue u.inv t = 1 := congrArg (fun a : C(T, K) => a t) u.val_inv
  rw [h, zero_mul] at h'
  exact zero_ne_one h'

lemma ringValue_unit_inv (u : ((perfdData K).ring.obj (op T))ˣ) (t : T) :
    ringValue u⁻¹.1 t = (ringValue u.1 t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (congrArg (fun a : C(T, K) => a t) u.inv_val)

/-- There is a unit whose values are not one. -/
lemma exists_unit_ne_one (T : Profinite.{0}) :
    ∃ u : ((perfdData K).ring.obj (op T))ˣ, ∀ t, ringValue u.1 t ≠ 1 := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hc₀ : c ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hc)
  refine ⟨Units.map (ContinuousMap.C : K →+* C(T, K)).toMonoidHom (Units.mk0 c hc₀), fun _ h => ?_⟩
  have h' : c = 1 := h
  rw [h', norm_one] at hc
  exact lt_irrefl _ hc

end Functions

variable (K : Type) [NontriviallyNormedField K] [ProperSpace K] [TotallyDisconnectedSpace K]

/-- The projective line as a profinite set. -/
def projectiveLine : Profinite.{0} :=
  have := totallyDisconnectedSpace_onePoint K
  Profinite.of (OnePoint K)

variable {K} {T : Profinite.{0}}

/-- The value of a map to the projective line. -/
def lineValue (x : T ⟶ projectiveLine K) (t : T) : OnePoint K := x t

lemma continuous_lineValue (x : T ⟶ projectiveLine K) : Continuous (lineValue x) :=
  (ConcreteCategory.hom x).continuous

lemma line_ext {x y : T ⟶ projectiveLine K} (h : ∀ t, lineValue x t = lineValue y t) : x = y :=
  ConcreteCategory.hom_ext (C := Profinite) _ _ h

/-- The map to the projective line given by a continuous function. -/
def ofLineValue (h : T → OnePoint K) (hh : Continuous h) : T ⟶ projectiveLine K :=
  ConcreteCategory.ofHom (C := Profinite) (X := T) (Y := projectiveLine K) ⟨h, hh⟩

/-- The units act on the maps to the projective line. -/
instance lineAction (T : Profinite.{0}) :
    MulAction ((perfdData K).ring.obj (op T))ˣ (T ⟶ projectiveLine K) where
  smul u x := ofLineValue (fun t => scale (ringValue u.1 t) (lineValue x t)) (continuous_scale
    (continuous_ringValue u.1) (ringValue_unit_ne_zero u) (continuous_lineValue x))
  one_smul x := line_ext fun t => scale_one (lineValue x t)
  mul_smul u v x := line_ext fun t => scale_mul (ringValue u.1 t) (ringValue v.1 t) (lineValue x t)

/-- If a map to the projective line takes finitely many values, the sieve of the maps on which it is
constant covers. -/
lemma mem_vTopology_of_values {x : T ⟶ projectiveLine K} {ι : Type} [Finite ι] (z : ι → OnePoint K)
    (hx : ∀ t, ∃ i, lineValue x t = z i) {R : Sieve T}
    (hR : ∀ (i : ι) (W : Profinite.{0}) (g : W ⟶ T), (∀ w, lineValue x (g w) = z i) → R g) :
    R ∈ (perfdData K).vTopology T := by
  have (i : ι) : CompactSpace {t | lineValue x t = z i} := isCompact_iff_compactSpace.1
    (isClosed_eq (continuous_lineValue x) continuous_const).isCompact
  exact mem_vTopology_of_finite (X := fun i => Profinite.of {t | lineValue x t = z i})
    (fun i => ConcreteCategory.ofHom (C := Profinite) ⟨Subtype.val, continuous_subtype_val⟩)
    (fun i => hR i _ _ fun w => w.2) fun t => (hx t).imp fun i hi => ⟨⟨t, hi⟩, rfl⟩

/-- The maps to a subset of the projective line. -/
def mapsTo (s : Set (OnePoint K)) : Subfunctor (yoneda.obj (projectiveLine K)) where
  obj T := {x | ∀ t : T.unop, lineValue x t ∈ s}
  map g _ hx t := hx (g.unop t)

/-- The maps to the affine line and to `∞` do not cover the projective line in the v-topology: the
image of a profinite set in the affine line is bounded. -/
lemma sheafify_mapsTo_ne_top :
    (mapsTo (K := K) {∞}ᶜ ⊔ mapsTo {∞}).sheafify (perfdData K).vTopology ≠ ⊤ := fun h => by
  have h₁ : 𝟙 (projectiveLine K) ∈ ((mapsTo (K := K) {∞}ᶜ ⊔ mapsTo {∞}).sheafify
    (perfdData K).vTopology).obj (op (projectiveLine K)) := h ▸ trivial
  obtain ⟨ι, _, X, g, hg, hs⟩ := exists_finite_of_mem_vTopology h₁
  have h₂ (i : ι) : IsClosed (Set.range (lineValue (g i)) ∩ {∞}ᶜ) := by
    have h : (∀ t, lineValue (g i) t ≠ ∞) ∨ ∀ t, lineValue (g i) t = ∞ := hg i
    obtain h | h := h
    · rw [Set.inter_eq_left.2 (Set.range_subset_iff.2 h)]
      exact (isCompact_range (continuous_lineValue (g i))).isClosed
    · rw [Set.eq_empty_of_forall_notMem (s := Set.range (lineValue (g i)) ∩ {∞}ᶜ)
        fun _ hx => hx.2 (Set.range_subset_iff.2 h hx.1)]
      exact isClosed_empty
  have h₃ : ((↑) '' (Set.univ : Set K) : Set (OnePoint K)) =
      ⋃ i, (Set.range (lineValue (g i)) ∩ {∞}ᶜ) := by
    rw [← Set.iUnion_inter, Set.image_univ, ← compl_infty, eq_comm, Set.inter_eq_right]
    exact fun x _ => Set.mem_iUnion.2 (hs x)
  exact noncompact_univ K (isClosed_image_coe.1 (h₃ ▸ isClosed_iUnion_of_finite h₂)).2

end ComplementaryLemmas.ProfiniteVSite
