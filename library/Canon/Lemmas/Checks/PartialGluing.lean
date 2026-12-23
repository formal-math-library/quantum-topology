import Canon.Topology.PiecewiseLinear.PartialGluing
import Mathlib.Logic.Equiv.Option

/-!
# Partial gluings are tetrahedra with some faces identified in pairs

To identify some of the faces of `n` tetrahedra in pairs one says which faces are paired, and for
every two paired faces how the three corners of the one go to the three corners of the other.  Each
such choice is a `PartialGluing n` in exactly one way, and what it identifies are the points of the
faces that have equal coordinates at corresponding corners.

* `Checks.PartialGluing.Identification`: tetrahedra with some faces identified in pairs.
* `Checks.PartialGluing.Identification.toPartialGluing_bijective`
* `Checks.PartialGluing.Identification.glued_toPartialGluing_iff`
-/

namespace Checks.PartialGluing

/-- The corners of the face `(t, a)`, which lies opposite the corner `a` of the tetrahedron `t`. -/
abbrev Corner {n : ℕ} (f : Fin n × Fin 4) : Type :=
  {c : Fin 4 // c ≠ f.2}

/-- The permutation of the labels that extends a bijection of the corners of two faces and carries
the corner opposite the one face to the corner opposite the other. -/
def extend {n : ℕ} {f g : Fin n × Fin 4} (e : Corner f ≃ Corner g) : Equiv.Perm (Fin 4) :=
  (Equiv.optionSubtypeNe f.2).symm.trans ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe g.2))

variable {n : ℕ} {f g : Fin n × Fin 4}

/-- The extended permutation carries the corner opposite the one face to the corner opposite the
other. -/
theorem extend_opposite (e : Corner f ≃ Corner g) : extend e f.2 = g.2 := by
  simp [extend]

/-- On the corners of the face the extended permutation is the given bijection. -/
theorem extend_apply (e : Corner f ≃ Corner g) (c : Corner f) : extend e c = e c := by
  simp [extend, c.2]

/-- A permutation that carries the opposite corner to the opposite corner is the extension of `e`
exactly when it agrees with `e` on the corners of the face. -/
theorem eq_extend_iff (e : Corner f ≃ Corner g) {σ : Equiv.Perm (Fin 4)} (h : σ f.2 = g.2) :
    σ = extend e ↔ ∀ c : Corner f, σ c = e c := by
  refine ⟨fun h' c => h' ▸ extend_apply e c, fun hσ => Equiv.ext fun c => ?_⟩
  by_cases hc : c = f.2
  · rw [hc, h, extend_opposite]
  · exact (hσ ⟨c, hc⟩).trans (extend_apply e ⟨c, hc⟩).symm

/-- The extension of the inverse bijection is the inverse permutation. -/
theorem extend_symm (e : Corner f ≃ Corner g) : extend e.symm = (extend e)⁻¹ := by
  refine Equiv.ext fun c => ?_
  rw [Equiv.Perm.eq_inv_iff_eq]
  by_cases hc : c = g.2
  · rw [hc, extend_opposite, extend_opposite]
  · rw [extend_apply e.symm ⟨c, hc⟩, extend_apply, e.apply_symm_apply]

/-- Different bijections of the corners have different extensions. -/
theorem extend_injective : Function.Injective (extend : (Corner f ≃ Corner g) → _) := fun e e' h =>
  Equiv.ext fun c => Subtype.ext <|
    (extend_apply e c).symm.trans ((DFunLike.congr_fun h c.1).trans (extend_apply e' c))

/-- Every permutation that matches the opposite corners extends a bijection of the faces. -/
theorem exists_eq_extend {σ : Equiv.Perm (Fin 4)} (h : σ f.2 = g.2) :
    ∃ e : Corner f ≃ Corner g, σ = extend e :=
  ⟨σ.subtypeEquiv fun c => by rw [← h, σ.injective.ne_iff], (eq_extend_iff _ h).2 fun _ => rfl⟩

/-- A partial gluing is determined by its pairing. -/
theorem eq_of_pairing_eq {G H : PartialGluing n} (h : G.pairing = H.pairing) : G = H := by
  cases G
  cases H
  cases h
  rfl

/-- A way to identify some of the faces of `n` tetrahedra in pairs. -/
structure Identification (n : ℕ) where
  /-- The face with which a face is paired, if there is one. -/
  m : Fin n × Fin 4 → Option (Fin n × Fin 4)
  m_symm : ∀ f g, m f = some g → m g = some f
  m_ne : ∀ f, m f ≠ some f
  /-- Where the corners of a face go. -/
  corner : ∀ f g, m f = some g → (Corner f ≃ Corner g)
  corner_symm : ∀ f g h, corner g f (m_symm f g h) = (corner f g h).symm

namespace Identification

variable (I : Identification n)

/-- The partner of a face with the permutation of the labels. -/
def pairing (f : Fin n × Fin 4) : Option ((Fin n × Fin 4) × Equiv.Perm (Fin 4)) :=
  (I.m f).attach.map fun g => (g.1, extend (I.corner f g.1 g.2))

/-- A face is paired with `g` by the permutation `σ` exactly when `g` is its partner and `σ` extends
the bijection of their corners. -/
theorem pairing_eq_some_iff {σ : Equiv.Perm (Fin 4)} :
    I.pairing f = some (g, σ) ↔ ∃ h : I.m f = some g, σ = extend (I.corner f g h) := by
  rw [pairing, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨g, h⟩, -, hg⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨g, h⟩, by simp [h], rfl⟩

/-- The partial gluing of an identification. -/
def toPartialGluing : PartialGluing n where
  pairing := I.pairing
  pairing_symm f g σ h := by
    obtain ⟨h', rfl⟩ := I.pairing_eq_some_iff.1 h
    exact I.pairing_eq_some_iff.2 ⟨I.m_symm f g h', by rw [I.corner_symm f g h', extend_symm]⟩
  pairing_ne f g σ h := by
    rintro rfl
    exact I.m_ne g (I.pairing_eq_some_iff.1 h).1
  pairing_opposite f g σ h := by
    obtain ⟨h', rfl⟩ := I.pairing_eq_some_iff.1 h
    exact extend_opposite _

/-- **Every partial gluing is that of exactly one way to identify some faces in pairs.** -/
theorem toPartialGluing_bijective :
    Function.Bijective (toPartialGluing : Identification n → PartialGluing n) := by
  refine ⟨fun I J h => ?_, fun G => ?_⟩
  · have hp : ∀ f, I.pairing f = J.pairing f := congrFun (congrArg PartialGluing.pairing h)
    have hm : I.m = J.m := funext fun f => Option.ext fun g => by
      have h := hp f
      constructor
      · intro hg
        rw [I.pairing_eq_some_iff.2 ⟨hg, rfl⟩] at h
        exact (J.pairing_eq_some_iff.1 h.symm).1
      · intro hg
        rw [J.pairing_eq_some_iff.2 ⟨hg, rfl⟩] at h
        exact (I.pairing_eq_some_iff.1 h).1
    have hc : ∀ f g h h', I.corner f g h = J.corner f g h' := fun f g h h' => by
      have := I.pairing_eq_some_iff.2 ⟨h, rfl⟩
      rw [hp, J.pairing_eq_some_iff] at this
      exact extend_injective this.2
    obtain ⟨m, h₁, h₂, corner, h₃⟩ := I
    obtain ⟨m', h₁', h₂', corner', h₃'⟩ := J
    obtain rfl : m = m' := hm
    obtain rfl : corner = corner' := funext fun f => funext fun g => funext fun h => hc f g h h
    rfl
  · have key : ∀ f g, (G.pairing f).map Prod.fst = some g →
        ∃ e : Corner f ≃ Corner g, G.pairing f = some (g, extend e) := fun f g h => by
      obtain ⟨⟨g, σ⟩, hg, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨e, rfl⟩ := exists_eq_extend (G.pairing_opposite f g σ hg)
      exact ⟨e, hg⟩
    choose e he using key
    refine ⟨⟨fun f => (G.pairing f).map Prod.fst, fun f g h => ?_, fun f h => ?_, e,
      fun f g h => ?_⟩, ?_⟩
    · rw [G.pairing_symm f g _ (he f g h)]
      rfl
    · exact G.pairing_ne f f _ (he f f h) rfl
    · have h' := (he g f (by rw [G.pairing_symm f g _ (he f g h)]; rfl)).symm.trans
        (G.pairing_symm f g _ (he f g h))
      exact extend_injective ((Prod.mk.inj (Option.some.inj h')).2.trans (extend_symm _).symm)
    · refine eq_of_pairing_eq (funext fun f => Option.ext fun ⟨g, σ⟩ => ?_)
      refine (pairing_eq_some_iff _).trans ⟨?_, fun h => ?_⟩
      · rintro ⟨h, rfl⟩
        exact he f g h
      · have h' : (G.pairing f).map Prod.fst = some g := by rw [h]; rfl
        exact ⟨h', (Prod.mk.inj (Option.some.inj (h.symm.trans (he f g h')))).2⟩

/-- **The points that are identified.**  A point `x` is identified with `y` when they lie on two
paired faces and have equal coordinates at corresponding corners of these. -/
theorem glued_toPartialGluing_iff (x y : Σ _ : Fin n, stdSimplex ℝ (Fin 4)) :
    I.toPartialGluing.Glued x y ↔ ∃ (f g : _) (h : I.m f = some g), f.1 = x.1 ∧ g.1 = y.1 ∧
      (x.2 : Fin 4 → ℝ) f.2 = 0 ∧ (y.2 : Fin 4 → ℝ) g.2 = 0 ∧
        ∀ c, (y.2 : Fin 4 → ℝ) (I.corner f g h c) = (x.2 : Fin 4 → ℝ) c := by
  constructor
  · rintro ⟨a, g, σ, h, hx, hg, hy⟩
    obtain ⟨h', rfl⟩ := I.pairing_eq_some_iff.1 h
    refine ⟨(x.1, a), g, h', rfl, hg, hx, ?_, fun c => ?_⟩
    · rw [← extend_opposite (I.corner (x.1, a) g h'), hy, hx]
    · rw [← extend_apply, hy]
  · rintro ⟨⟨t, a⟩, g, h, rfl, hg, hx, hy, hc⟩
    refine ⟨a, g, _, I.pairing_eq_some_iff.2 ⟨h, rfl⟩, hx, hg, fun c => ?_⟩
    by_cases hca : c = a
    · rw [hca, extend_opposite (I.corner (x.1, a) g h), hx, hy]
    · rw [extend_apply (I.corner (x.1, a) g h) ⟨c, hca⟩, hc]

end Identification

end Checks.PartialGluing
