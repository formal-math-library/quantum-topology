/-
The super Euclidean plane and families of super Euclidean surfaces.
-/
import Canon.Lemmas.FurtherTheory.StolzTeichner.Points
import Canon.Lemmas.FurtherTheory.StolzTeichner.Values

/-!
# Super Euclidean surfaces

The super Euclidean plane `𝔼^{2|1}` has the coordinates `z`, `z̄`, `θ`.  Its group of isometries is
the semidirect product of the translations by its points with `Spin(2)`; families of surfaces over a
supermanifold are built from open pieces of `S × 𝔼^{2|1}` by isometries that depend on `S`.

## Main definitions

* `FurtherTheory.PlanePoint M U`: points of `𝔼^{2|1}` over an open set of a supermanifold.
* `FurtherTheory.PlaneIsometry S V`: points of its isometry group, with their product
  `PlaneIsometry.mul` and their action `PlaneIsometry.act`.
* `FurtherTheory.EuclideanFamily S`: families of super Euclidean surfaces over `S`, with their
  isometries `EuclideanFamily.Isometry`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

/-- A point of the super Euclidean plane `𝔼^{2|1}` over an open set `U` of a supermanifold: two even
functions `z` and `z̄` whose values are complex conjugates of each other, and an odd function `θ`.

See more: stolz-teichner-supersymmetric-field-theories p.47
See more: stolz-teichner-supersymmetric-field-theories p.48 -/
@[ext]
structure PlanePoint (M : CSManifold.{u}) (U : Opens M.space) where
  /-- The coordinate `z`. -/
  z : M.functions U
  /-- The coordinate `z̄`. -/
  zbar : M.functions U
  /-- The odd coordinate. -/
  θ : M.functions U
  parity_z : (M.functions U).parity z = z
  parity_zbar : (M.functions U).parity zbar = zbar
  parity_θ : (M.functions U).parity θ = -θ
  conj : ∀ x ∈ U, ∃ c : ℂ, M.HasValue z x c ∧ M.HasValue zbar x (starRingEnd ℂ c)

namespace PlanePoint

variable {M N : CSManifold.{u}}

/-- The restriction of a point to a smaller open set. -/
def restrict {U V : Opens M.space} (m : PlanePoint M U) (h : V ≤ U) : PlanePoint M V where
  z := M.restrict h m.z
  zbar := M.restrict h m.zbar
  θ := M.restrict h m.θ
  parity_z := by rw [← (M.restrict h).map_parity, m.parity_z]
  parity_zbar := by rw [← (M.restrict h).map_parity, m.parity_zbar]
  parity_θ := by rw [← (M.restrict h).map_parity, m.parity_θ, map_neg]
  conj x hx := let ⟨c, hc, hc'⟩ := m.conj x (h hx); ⟨c, hc.restrict h hx, hc'.restrict h hx⟩

/-- The composite of a point with a morphism of supermanifolds. -/
def pullback {U : Opens N.space} (m : PlanePoint N U) (f : CSManifold.Hom M N) :
    PlanePoint M (Opens.comap f.toContinuousMap U) where
  z := f.pullback U m.z
  zbar := f.pullback U m.zbar
  θ := f.pullback U m.θ
  parity_z := by rw [← (f.pullback U).map_parity, m.parity_z]
  parity_zbar := by rw [← (f.pullback U).map_parity, m.parity_zbar]
  parity_θ := by rw [← (f.pullback U).map_parity, m.parity_θ, map_neg]
  conj x hx := let ⟨c, hc, hc'⟩ := m.conj (f x) hx; ⟨c, hc.pullback f, hc'.pullback f⟩

end PlanePoint

/-- A point of the isometry group of the super Euclidean plane over an open set `V` of a
supermanifold: a translation, by a point of the plane, and an element of `Spin(2)`, given by an
invertible even function with values of modulus one.

See more: stolz-teichner-supersymmetric-field-theories p.47
See more: stolz-teichner-supersymmetric-field-theories p.48 -/
@[ext]
structure PlaneIsometry (S : CSManifold.{u}) (V : Opens S.space) where
  /-- The translation. -/
  shift : PlanePoint S V
  /-- The element of `Spin(2)`. -/
  spin : (S.functions V).carrierˣ
  parity_spin : (S.functions V).parity spin = spin
  norm_spin : ∀ x ∈ V, ∃ c : ℂ, ‖c‖ = 1 ∧ S.HasValue (spin : S.functions V) x c

namespace PlaneIsometry

variable {M S : CSManifold.{u}} {V : Opens S.space} {x : S.space}

theorem parity_inv (g : PlaneIsometry S V) :
    (S.functions V).parity ↑g.spin⁻¹ = (↑g.spin⁻¹ : S.functions V) := by
  refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
  nth_rw 1 [← g.parity_spin]
  rw [← map_mul, Units.mul_inv, map_one]

theorem exists_value (g : PlaneIsometry S V) (hx : x ∈ V) :
    ∃ (φ : S.functions V →ₐ[ℂ] ℂ) (v : ℂ), (∀ a c, S.HasValue a x c ↔ φ a = c) ∧ ‖v‖ = 1 ∧
      φ g.spin = v ∧ φ ↑g.spin⁻¹ = starRingEnd ℂ v := by
  obtain ⟨φ, hφ⟩ := S.exists_value hx
  obtain ⟨v, hv, hv'⟩ := g.norm_spin x hx
  rw [hφ] at hv'
  have h : φ ↑g.spin⁻¹ * v = 1 := by rw [← hv', ← map_mul, Units.inv_mul, map_one]
  have h' : starRingEnd ℂ v * v = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
    norm_num
  exact ⟨φ, v, hφ, hv, hv',
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h) (h.trans h'.symm)⟩

/-- The action of an isometry on the points of the plane.  The element `v` of `Spin(2)` turns `z` by
`v²`, `z̄` by `v⁻²` and `θ` by `v⁻¹`, and the translation by `(a, ā, η)` follows:
`(z, z̄, θ) ↦ (a + v² z, ā + v⁻² z̄ + η v⁻¹ θ, η + v⁻¹ θ)`.

See more: stolz-teichner-supersymmetric-field-theories p.47
See more: stolz-teichner-supersymmetric-field-theories p.48 -/
def act (g : PlaneIsometry S V) (m : PlanePoint S V) : PlanePoint S V where
  z := g.shift.z + g.spin ^ 2 * m.z
  zbar := g.shift.zbar + ↑g.spin⁻¹ ^ 2 * m.zbar + g.shift.θ * (↑g.spin⁻¹ * m.θ)
  θ := g.shift.θ + ↑g.spin⁻¹ * m.θ
  parity_z := by
    rw [map_add, map_mul, map_pow, g.shift.parity_z, g.parity_spin, m.parity_z]
  parity_zbar := by
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow, g.shift.parity_zbar, g.parity_inv,
      m.parity_zbar, g.shift.parity_θ, m.parity_θ, mul_neg, neg_mul_neg]
  parity_θ := by
    rw [map_add, map_mul, g.shift.parity_θ, g.parity_inv, m.parity_θ, mul_neg, ← neg_add]
  conj x hx := by
    obtain ⟨φ, v, hφ, -, hv, hi⟩ := g.exists_value hx
    obtain ⟨a, ha, ha'⟩ := g.shift.conj x hx
    obtain ⟨c, hc, hc'⟩ := m.conj x hx
    have h := CSManifold.hasValue_mul_of_odd hx g.shift.parity_θ (↑g.spin⁻¹ * m.θ)
    simp only [hφ] at ha ha' hc hc' h ⊢
    refine ⟨_, rfl, ?_⟩
    simp only [map_add, map_mul, map_pow, ha, ha', hc, hc', hv, hi] at h ⊢
    rw [h, add_zero]

/-- The product of two isometries, in the semidirect product of the translations with `Spin(2)`.

See more: stolz-teichner-supersymmetric-field-theories p.47 -/
def mul (g h : PlaneIsometry S V) : PlaneIsometry S V where
  shift := g.act h.shift
  spin := g.spin * h.spin
  parity_spin := by rw [Units.val_mul, map_mul, g.parity_spin, h.parity_spin]
  norm_spin x hx := by
    obtain ⟨φ, v, hφ, hv, hv', -⟩ := g.exists_value hx
    obtain ⟨w, hw, hw'⟩ := h.norm_spin x hx
    simp only [hφ] at hw' ⊢
    exact ⟨v * w, by rw [norm_mul, hv, hw, one_mul], by rw [Units.val_mul, map_mul, hv', hw']⟩

/-- The isometry over an open set `W` of `M` that is the composite of one over the parameter space
`S` with a morphism `M → S`. -/
def along (p : CSManifold.Hom M S) {W : Opens M.space} (hW : W ≤ Opens.comap p.toContinuousMap V)
    (g : PlaneIsometry S V) : PlaneIsometry M W where
  shift := (g.shift.pullback p).restrict hW
  spin := Units.map
    (((M.restrict hW).comp (p.pullback V)).toAlgHom : S.functions V →* M.functions W) g.spin
  parity_spin := (((M.restrict hW).comp (p.pullback V)).map_parity _).symm.trans
    (congrArg ((M.restrict hW).comp (p.pullback V)).toAlgHom g.parity_spin)
  norm_spin x hx := by
    obtain ⟨v, hv, hv'⟩ := g.norm_spin (p x) (hW hx)
    exact ⟨v, hv, (hv'.pullback p).restrict hW hx⟩

/-- An isometry `g` over the parameter space `S` sends the point `m` of the plane over an open set
of `M → S` to the point `m'`.

See more: stolz-teichner-supersymmetric-field-theories p.47 -/
def Sends (p : CSManifold.Hom M S) (g : PlaneIsometry S V) {W : Opens M.space}
    (hW : W ≤ Opens.comap p.toContinuousMap V) (m m' : PlanePoint M W) : Prop :=
  m' = (g.along p hW).act m

end PlaneIsometry

/-- An open set of a supermanifold with coordinates in the super Euclidean plane, which are a point
of the plane over the open set. -/
abbrev PlaneChart (M : CSManifold.{u}) : Type u :=
  Σ U : Opens M.space, PlanePoint M U

namespace PlaneChart

variable {M N S : CSManifold.{u}}

/-- The open set. -/
abbrev domain (c : PlaneChart M) : Opens M.space :=
  c.1

/-- The coordinates. -/
abbrev coords (c : PlaneChart M) : PlanePoint M c.domain :=
  c.2

/-- The coordinates composed with a morphism. -/
def pullback (c : PlaneChart N) (f : CSManifold.Hom M N) : PlaneChart M :=
  ⟨Opens.comap f.toContinuousMap c.domain, c.coords.pullback f⟩

/-- Near the point `y` an isometry over the parameter space sends the coordinates `c` to `c'`. -/
def IsometricAt (p : CSManifold.Hom M S) (c c' : PlaneChart M) (y : M.space) : Prop :=
  ∃ (V : Opens S.space) (g : PlaneIsometry S V) (W : Opens M.space) (h : W ≤ c.domain)
    (h' : W ≤ c'.domain) (hV : W ≤ Opens.comap p.toContinuousMap V),
    y ∈ W ∧ g.Sends p hV (c.coords.restrict h) (c'.coords.restrict h')

/-- The projection to `S` and the coordinates identify the domain of `c` with an open part of
`S × 𝔼^{2|1}`, lying over an open set `O` of the reduced space: for every supermanifold `T`, a
morphism `T → S` and a point of the plane over `T` with values in `O` come from exactly one morphism
of `T` to the domain. -/
def IsOpenEmbedding (p : CSManifold.Hom M S) (c : PlaneChart M) : Prop :=
  ∃ O : Set (S.space × ℂ), IsOpen O ∧
    (∀ y ∈ c.domain, ∃ w, M.HasValue c.coords.z y w ∧ (p y, w) ∈ O) ∧
    ∀ (T : CSManifold.{u}) (f : CSManifold.Hom T S) (m : PlanePoint T ⊤),
      (∀ t, ∃ w, T.HasValue m.z t w ∧ (f t, w) ∈ O) →
        ∃! g : CSManifold.Hom T M, (∀ t, g t ∈ c.domain) ∧ p.comp g = f ∧
          c.coords.pullback g = m.restrict le_top

end PlaneChart

/-- A family of super Euclidean surfaces over a supermanifold `S`: a supermanifold over `S` with an
atlas of charts, which identify open sets with open parts of `S × 𝔼^{2|1}` and differ, near each
point, by an isometry of the plane that depends on the parameters.

See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: an atlas stands for the maximal one that contains it; the isometries between charts are asked for near each point of the overlap, where the charts determine them, and are no further data. -/
structure EuclideanFamily (S : CSManifold.{u}) : Type (u + 1) where
  /-- The total space. -/
  total : CSManifold.{u}
  /-- The projection to the parameters. -/
  proj : CSManifold.Hom total S
  /-- The charts. -/
  atlas : Set (PlaneChart total)
  isOpenEmbedding : ∀ c ∈ atlas, c.IsOpenEmbedding proj
  exists_chart : ∀ y, ∃ c ∈ atlas, y ∈ c.domain
  isometricAt : ∀ c ∈ atlas, ∀ c' ∈ atlas, ∀ y ∈ c.domain, y ∈ c'.domain →
    PlaneChart.IsometricAt proj c c' y

/-- An isometry of families of super Euclidean surfaces over a morphism `f : S' → S` of parameter
spaces: a morphism of the total spaces over `f` that in charts is, near each point, an isometry of
the plane depending on the parameters.

See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: the isometries of the plane that describe the morphism in charts are asked for near each point, where the morphism determines them, and are no further data. -/
@[ext]
structure EuclideanFamily.Isometry {S' S : CSManifold.{u}} (f : CSManifold.Hom S' S)
    (Y' : EuclideanFamily S') (Y : EuclideanFamily S) where
  /-- The morphism of the total spaces. -/
  map : CSManifold.Hom Y'.total Y.total
  proj_comp : Y.proj.comp map = f.comp Y'.proj
  isometricAt : ∀ c' ∈ Y'.atlas, ∀ c ∈ Y.atlas, ∀ y ∈ c'.domain, map y ∈ c.domain →
    PlaneChart.IsometricAt Y'.proj c' (c.pullback map) y

end FurtherTheory

end
