import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.AlgebraicTopology.StableHomotopy.AndersonDual.Sanity
import Canon.AlgebraicTopology.StableHomotopy.SignTwist.Sanity
import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann.Sanity
import Canon.Lemmas.StableHomotopy.EquivariantHomotopy
import Canon.Lemmas.StableHomotopy.EulerSign
import Canon.Lemmas.StableHomotopy.ExpTorsor
import Canon.Lemmas.StableHomotopy.FiberZero
import Canon.Lemmas.StableHomotopy.FibreSphereClass
import Canon.Lemmas.StableHomotopy.Roofs
import Canon.Lemmas.StableHomotopy.SignTwistPeriod
import Canon.Lemmas.StableHomotopy.SphereClass
import Canon.Lemmas.StableHomotopy.SuspensionActMap
import Canon.Lemmas.SymmetryType.Tower

/-!
# Tests: the partition function on the sphere and its Type

* `Complex.IsTypePTorsor`: the fibres of the exponential over the positive real numbers have
  Type P and those over the negative real numbers do not; a torsor of Type P is not empty, the
  group acts on it freely and transitively, its involution has exactly one fixed point and
  inverts the group that acts; a torsor under `ℤ(1)` with involution has Type P exactly when
  the involution has a fixed point, Type P passes along isomorphisms of torsors with
  involution, a torsor of Type P has no automorphism but the identity, and the dual of a torsor
  of Type P has Type P; the Type does not change when the involution is followed by the action
  of a square, and a torsor has Type N, that is, it is isomorphic to a fibre of the exponential
  over a negative real number, with complex conjugation, exactly when its involution, followed
  by the action of an element that is not a square, gives a torsor of Type P; a torsor of
  Type N does not have Type P, and a torsor under `ℤ(1)` with an involution that inverts the
  action has Type P or Type N; the product of two torsors of Type P has Type P, and the product
  of the fibres of the exponential over `r` and `r'`, the fibre over `r * r'`, has Type P
  exactly when `r * r'` is positive: the product of two torsors of Type N has Type P.
* `GSpectrum.Hom.HasTypePAt`: the value of the zero map into a target with `π_{m+1} = ℤ(1)`, on
  which the involution acts by the sign, has Type P, with the sphere spectrum and the real
  structure `γ` as an example without hypothesis, and so has the value on the trivial class of
  every map into such a target that is trivial on `π_{m+1}` of its source; a class that the map
  does not kill, or that the involution does not fix, has no value of Type P, and no value has
  Type P when the involution of the target is trivial or the group `π_{m+1}` of the target is
  trivial; the value has Type P exactly when the class has a lift to the homotopy fibre that the
  involution fixes, and it does not change along Borel weak equivalences of the source and the
  target; a value of Type P has no monodromy, that is, the map is trivial on `π_{m+1}` of its
  source, and the identity map, whose monodromy is everything, has no value of Type P; there is no
  monodromy when every class of `π_{m+1}` of the source has finite order; two equivariant maps
  that represent the same class of maps of Borel `ℤ/2`-spectra have values of the same Type, and
  so do a class and its inverse, the class of the manifold with the opposite orientation; for the
  Euler class `J → J ∧ S^σ` of the sign representation, a map that is not zero, on a spectrum `J`
  with `π_m J = ℤ(1)` and the trivial involution, the lifts of a class `s` are a torsor whose
  involution, followed by the action of the inverse of the class of `s`, has a fixed point: the
  value on `s` has Type P exactly when `s` is a square, on the sphere spectrum for the even
  multiples of the fundamental class, and the value on a class that is not a square is a torsor
  with involution of Type N.
* `SymmetryType.Stabilization.sphereClass`: the class of the sphere is fixed by the involution,
  so that the zero map into the sphere spectrum with the real structure `γ` has a value of
  Type P on it; it is not the trivial class, the class of the empty manifold, it has infinite
  order and it is not a square: the collapse of the base of the family to a point takes it to the
  fundamental class of the sphere `Sᵐ`.
* `SymmetryType.Stabilization.HasTypePOnSphere`: the classes that vanish on the universal family
  of spheres, among them the restrictions of the stable classes, have Type P on the sphere, for
  the sphere spectrum with the real structure `γ` as the target without hypothesis; the class
  of a map that is not trivial on the class of the sphere does not, and no class does when the
  involution of the target is trivial; for the class of a map `f` the value may be read from
  `f` itself, and
  the representatives that are strict models of `f` all give the answer of `f`; the property
  does not depend on the representative: every representative of a class on the universal
  family of spheres gives the same answer, every class has one, and the class of a map `f` has
  Type P exactly when the value of the collapse map followed by `f` on the class of the fibre
  sphere has Type P; for `SO(3)`, the zero class has Type P with the real structure on the target
  and not with the trivial involution, and for `O(n)` the restrictions of stable classes have it; the class over the fibre sphere at which a representative of a class with
  Type P on the sphere has its value of Type P is not trivial, has infinite order and is not a
  square.
-/

/-! ### Torsors of Type P -/

namespace Complex.IsTypePTorsor

open CategoryTheory Matrix StiefelThom

variable {K K' M : Type*} [Group K] [Group K'] [Group M] {d : K →* M} {θ : M → M} {L : Set M}

/-- A torsor under `ℤ(1)` with a point that the involution fixes has Type P: if `κ` identifies
`K` with `ℤ(1)`, the group `K` acts freely through `d`, the set `L` is the orbit of `x₀`, and `θ`
sends `d a * x₀` to `d a⁻¹ * x₀`, then `L` is isomorphic to `exp⁻¹(1) = ℤ(1)` with complex
conjugation. -/
theorem of_fixed (hd : Function.Injective d) (κ : K →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) (x₀ : M)
    (hL : ∀ x, x ∈ L ↔ ∃ a, d a * x₀ = x) (hθ : ∀ a : K, θ (d a * x₀) = d a⁻¹ * x₀) :
    Complex.IsTypePTorsor d θ L := by
  obtain ⟨e, he, h⟩ := Complex.exists_bijOn_exp_fiber_of_fixed d θ L hd κ hκ hκr x₀ hL hθ
    (r := 1) one_pos
  exact ⟨1, κ, e, one_pos, hκ, hκr, he, h⟩

/-- The type of a torsor does not change when the group that acts is replaced by an isomorphic
group. -/
theorem comp_mulEquiv (ε : K' ≃* K) :
    Complex.IsTypePTorsor (d.comp ε.toMonoidHom) θ L ↔ Complex.IsTypePTorsor d θ L := by
  constructor
  · rintro ⟨r, κ, e, hr, hκ, hκr, he, h⟩
    refine ⟨r, κ.comp ε.symm.toMonoidHom, e, hr, hκ.comp ε.symm.injective, ?_, he, fun x hx => ?_⟩
    · rw [← hκr]
      exact (ε.symm.surjective.range_comp κ)
    · refine ⟨(h x hx).1, fun a => ?_⟩
      have := (h x hx).2 (ε.symm a)
      simpa using this
  · rintro ⟨r, κ, e, hr, hκ, hκr, he, h⟩
    refine ⟨r, κ.comp ε.toMonoidHom, e, hr, hκ.comp ε.injective, ?_, he, fun x hx => ?_⟩
    · rw [← hκr]
      exact (ε.surjective.range_comp κ)
    · exact ⟨(h x hx).1, fun a => (h x hx).2 (ε a)⟩

/-- A torsor of Type P is not empty. -/
theorem nonempty (h : Complex.IsTypePTorsor d θ L) : L.Nonempty := by
  obtain ⟨r, κ, e, hr, -, -, he, -⟩ := h
  obtain ⟨x, hx, -⟩ := he.surjOn (show Complex.exp (Real.log r : ℂ) = r by
    rw [← Complex.ofReal_exp, Real.exp_log hr])
  exact ⟨x, hx⟩

/-- In a torsor of Type P the involution inverts the group: if `θ (d a * x) = d (τ a) * θ x` for
the elements `x` of the torsor, then `τ a = a⁻¹` for all `a`, as complex conjugation negates
`ℤ(1)`. -/
theorem inv_of_map_mul (h : Complex.IsTypePTorsor d θ L) (τ : K → K)
    (hτ : ∀ a, ∀ x ∈ L, θ (d a * x) = d (τ a) * θ x) (a : K) : τ a = a⁻¹ := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨r, κ, e, -, hκ, hκr, -, h⟩ := h
  have h1 := (h x hx).2 a
  have h2 := (h _ h1.1).1.2
  rw [hτ a x hx, ((h _ (h x hx).1.1).2 (τ a)).2, (h x hx).1.2, h1.2, map_add,
    Complex.conj_eq_neg_of_exp_eq_one (hκr ▸ Set.mem_range_self a :
      κ a ∈ {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})] at h2
  refine hκ (Multiplicative.toAdd.injective ?_)
  rw [map_inv]
  exact add_right_cancel h2

/-- The fibre of the exponential over a real number `r`, with complex conjugation and with the
translations by `ℤ(1)`, through any injective homomorphism `d` of a group `K` into `ℂ` whose
image is the kernel `ℤ(1)` of the exponential, has Type P if and only if `r` is positive: the
fibres over the negative real numbers are the torsors with involution of Type N. -/
theorem exp_fiber_iff {d : K →* Multiplicative ℂ} (hd : Function.Injective d)
    (hdr : Set.range d = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) {r : ℝ} :
    Complex.IsTypePTorsor d
      (fun x : Multiplicative ℂ =>
        Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x)))
      {z : Multiplicative ℂ | Complex.exp (Multiplicative.toAdd z) = r} ↔ 0 < r :=
  Complex.exists_bijOn_exp_fiber_iff_pos hd hdr

/-- The involution of a torsor of Type P has exactly one fixed point; that of a torsor of Type N
has none. -/
theorem existsUnique_fixed (h : Complex.IsTypePTorsor d θ L) : ∃! x, x ∈ L ∧ θ x = x := by
  obtain ⟨r, κ, e, hr, -, -, he, h⟩ := h
  exact Complex.existsUnique_fixed_of_bijOn_exp_fiber hr he fun x hx => (h x hx).1

/-- The group acts freely on a torsor of Type P: the homomorphism `d` is injective. -/
theorem injective (h : Complex.IsTypePTorsor d θ L) : Function.Injective d := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨r, κ, e, hr, hκ, -, he, h'⟩ := h
  exact Complex.injective_of_map_mul_eq_add hκ fun a => ((h' x hx).2 a).2

/-- The group acts transitively on a torsor of Type P. -/
theorem exists_mul_eq (h : Complex.IsTypePTorsor d θ L) {x y : M} (hx : x ∈ L) (hy : y ∈ L) :
    ∃ a, d a * x = y := by
  obtain ⟨r, κ, e, hr, hκ, hκr, he, h'⟩ := h
  have h1 : Complex.exp (e y - e x) = 1 := by
    rw [Complex.exp_sub, show Complex.exp (e x) = r from he.mapsTo hx,
      show Complex.exp (e y) = r from he.mapsTo hy, div_self (Complex.ofReal_ne_zero.2 hr.ne')]
  obtain ⟨a, ha⟩ : Multiplicative.ofAdd (e y - e x) ∈ Set.range κ := by
    rw [hκr]
    exact h1
  refine ⟨a, he.injOn ((h' x hx).2 a).1 hy ?_⟩
  rw [((h' x hx).2 a).2, ha, toAdd_ofAdd, sub_add_cancel]

/-- The involution of a torsor of Type P turns the action of an element of the group into the
action of its inverse, as complex conjugation does with the translations by `ℤ(1)`. -/
theorem map_mul_of_mem (h : Complex.IsTypePTorsor d θ L) {x : M} (hx : x ∈ L) (a : K) :
    θ (d a * x) = d a⁻¹ * θ x := by
  obtain ⟨r, κ, e, hr, hκ, hκr, he, h'⟩ := h
  have hper : Complex.exp (Multiplicative.toAdd (κ a)) = 1 :=
    (hκr ▸ Set.mem_range_self a : κ a ∈ {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
  have hax := (h' x hx).2 a
  have hθx := (h' x hx).1
  refine he.injOn (h' _ hax.1).1.1 ((h' _ hθx.1).2 a⁻¹).1 ?_
  rw [(h' _ hax.1).1.2, hax.2, ((h' _ hθx.1).2 a⁻¹).2, hθx.2, map_add, map_inv, toAdd_inv,
    Complex.conj_eq_neg_of_exp_eq_one hper]

/-- A torsor with involution has Type P exactly when it is a torsor under a group isomorphic to
`ℤ(1)` with a point that the involution fixes, the involution turning the action of an element
on that point into the action of its inverse: the fixed point is the real point of the fibre of
the exponential. -/
theorem iff_exists_fixed :
    Complex.IsTypePTorsor d θ L ↔ Function.Injective d ∧
      (∃ κ : K →* Multiplicative ℂ, Function.Injective κ ∧
        Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) ∧
      ∃ x₀, (∀ x, x ∈ L ↔ ∃ a, d a * x₀ = x) ∧ ∀ a : K, θ (d a * x₀) = d a⁻¹ * x₀ := by
  constructor
  · intro h
    obtain ⟨x₀, ⟨hx₀, hfix⟩, -⟩ := h.existsUnique_fixed
    refine ⟨h.injective, ?_, x₀, fun x => ⟨fun hx => h.exists_mul_eq hx₀ hx, ?_⟩, fun a => ?_⟩
    · obtain ⟨r, κ, e, hr, hκ, hκr, he, h'⟩ := h
      exact ⟨κ, hκ, hκr⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨r, κ, e, hr, hκ, hκr, he, h'⟩ := h
      exact ((h' x₀ hx₀).2 a).1
    · rw [h.map_mul_of_mem hx₀ a, hfix]
  · rintro ⟨hd, ⟨κ, hκ, hκr⟩, x₀, hL, hθ⟩
    exact Complex.IsTypePTorsor.of_fixed hd κ hκ hκr x₀ hL hθ

/-- The Type of a torsor with involution does not change when the involution is followed by
the action of a square: the action of `b` is an isomorphism of the torsor with the involution
`θ` to the torsor with the involution `x ↦ b² • θ x`. -/
theorem translate_mul_self_iff (b : K) :
    Complex.IsTypePTorsor d (fun x => d (b * b) * θ x) L ↔ Complex.IsTypePTorsor d θ L := by
  have key : ∀ (θ : M → M) (b : K), Complex.IsTypePTorsor d θ L →
      Complex.IsTypePTorsor d (fun x => d (b * b) * θ x) L := by
    intro θ b h
    obtain ⟨hd, ⟨κ, hκ, hκr⟩, x₀, hL, hθ⟩ := iff_exists_fixed.1 h
    have hcomm : ∀ a c : K, a * c = c * a := fun a c =>
      hκ (by rw [map_mul, map_mul, mul_comm])
    refine of_fixed hd κ hκ hκr (d b * x₀) (fun x => ?_) fun a => ?_
    · rw [hL]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a * b⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a * b, by rw [map_mul, mul_assoc]⟩
    · show d (b * b) * θ (d a * (d b * x₀)) = d a⁻¹ * (d b * x₀)
      rw [← mul_assoc (d a), ← map_mul, hθ, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
        _root_.mul_inv_rev, mul_assoc b, mul_inv_cancel_left, hcomm]
  refine ⟨fun h => ?_, key θ b⟩
  have h' := key _ b⁻¹ h
  have hθ : (fun x => d (b⁻¹ * b⁻¹) * (d (b * b) * θ x)) = θ := by
    funext x
    rw [← mul_assoc, ← map_mul, mul_assoc b⁻¹, inv_mul_cancel_left, inv_mul_cancel, map_one,
      one_mul]
  rwa [hθ] at h'

/-- A torsor with involution of Type N (Example B.5): if the torsor with the involution
`x ↦ g • θ x`, the involution `θ` followed by the action of an element `g` that is not a square,
has Type P, then the torsor with the involution `θ` does not: it is isomorphic to a fibre of the
exponential over a negative real number, with complex conjugation. The model is
`π√-1 + ℤ(1)`, where complex conjugation followed by the translation by `2π√-1` fixes `π√-1`. -/
theorem not_and_exists_neg_of_translate (g : K) (hg : ¬ ∃ b : K, b * b = g)
    (h : Complex.IsTypePTorsor d (fun x => d g * θ x) L) :
    ¬ Complex.IsTypePTorsor d θ L ∧
      ∃ (r : ℝ) (κ : K →* Multiplicative ℂ) (e : M → ℂ), r < 0 ∧ Function.Injective κ ∧
        Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} ∧
        Set.BijOn e L {z | Complex.exp z = r} ∧
        ∀ x ∈ L, (θ x ∈ L ∧ e (θ x) = (starRingEnd ℂ) (e x)) ∧
          ∀ a : K, d a * x ∈ L ∧ e (d a * x) = Multiplicative.toAdd (κ a) + e x := by
  obtain ⟨hd, ⟨κ, hκ, hκr⟩, x₀, hL, hθ⟩ := iff_exists_fixed.1 h
  have hcomm : ∀ a c : K, a * c = c * a := fun a c =>
    hκ (by rw [map_mul, map_mul, mul_comm])
  have hθ' : ∀ a : K, θ (d a * x₀) = d (g⁻¹ * a⁻¹) * x₀ := fun a => by
    rw [map_mul, mul_assoc, ← hθ a, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hfix : ∀ x ∈ L, θ x ≠ x := by
    intro x hx hfx
    obtain ⟨a, rfl⟩ := (hL x).1 hx
    rw [hθ'] at hfx
    have ha : g⁻¹ * a⁻¹ = a := hd (mul_right_cancel hfx)
    exact hg ⟨a⁻¹, by
      rw [← _root_.mul_inv_rev, inv_eq_iff_eq_inv.2 (eq_mul_of_mul_inv_eq ha).symm]⟩
  have hx₀ : θ x₀ = d g⁻¹ * x₀ := by
    have := hθ' 1
    rwa [map_one, one_mul, inv_one, mul_one] at this
  refine ⟨fun hP => ?_, ?_⟩
  · obtain ⟨x, ⟨hx, hfx⟩, -⟩ := hP.existsUnique_fixed
    exact hfix x hx hfx
  · obtain ⟨e, he, h'⟩ := Complex.exists_bijOn_exp_fiber_of_forall_ne hd κ hκ hκr x₀ hL
      ((hL _).2 ⟨g⁻¹, hx₀.symm⟩)
      (fun a => by rw [hθ' a, hx₀, ← mul_assoc, ← map_mul, hcomm]) hfix
      (r := -1) (by norm_num)
    exact ⟨-1, κ, e, by norm_num, hκ, hκr, he, h'⟩

/-- Conversely, in a torsor with involution of Type N, isomorphic to a fibre of the exponential
over a negative real number with complex conjugation, the involution followed by the action of
an element `g` that is not a square has a fixed point: the torsor with the involution
`x ↦ g • θ x` has Type P. -/
theorem translate_of_exists_neg (g : K) (hg : ¬ ∃ b : K, b * b = g)
    (h : ∃ (r : ℝ) (κ : K →* Multiplicative ℂ) (e : M → ℂ), r < 0 ∧ Function.Injective κ ∧
      Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} ∧
      Set.BijOn e L {z | Complex.exp z = r} ∧
      ∀ x ∈ L, (θ x ∈ L ∧ e (θ x) = (starRingEnd ℂ) (e x)) ∧
        ∀ a : K, d a * x ∈ L ∧ e (d a * x) = Multiplicative.toAdd (κ a) + e x) :
    Complex.IsTypePTorsor d (fun x => d g * θ x) L := by
  obtain ⟨r, κ, e, hr, hκ, hκr, he, h⟩ := h
  have hper : ∀ a : K, Complex.exp (Multiplicative.toAdd (κ a)) = 1 := fun a =>
    (hκr ▸ Set.mem_range_self a : κ a ∈ {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
  -- half the period of `g` is not a period
  have hhalf : Complex.exp (Multiplicative.toAdd (κ g) / 2) = -1 := by
    have h1 : Complex.exp (Multiplicative.toAdd (κ g) / 2) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul]
      have : ((2 : ℕ) : ℂ) * (Multiplicative.toAdd (κ g) / 2) = Multiplicative.toAdd (κ g) := by
        push_cast; ring
      rw [this, hper]
    rcases sq_eq_one_iff.1 h1 with h2 | h2
    · exfalso
      obtain ⟨b, hb⟩ : Multiplicative.ofAdd (Multiplicative.toAdd (κ g) / 2) ∈ Set.range κ := by
        rw [hκr]
        exact h2
      refine hg ⟨b, hκ (Multiplicative.toAdd.injective ?_)⟩
      rw [map_mul, toAdd_mul, hb, toAdd_ofAdd]
      ring
    · exact h2
  have hc : Complex.exp (-(Multiplicative.toAdd (κ g) / 2)) = -1 := by
    rw [Complex.exp_neg, hhalf]
    norm_num
  refine ⟨-r, κ, fun x => e x - Multiplicative.toAdd (κ g) / 2, by linarith, hκ, hκr,
    ⟨fun x hx => ?_, fun x hx y hy hxy => he.injOn hx hy (sub_left_injective hxy), fun z hz => ?_⟩,
    fun x hx => ⟨⟨((h _ (h x hx).1.1).2 g).1, ?_⟩, fun a => ⟨((h x hx).2 a).1, ?_⟩⟩⟩
  · show Complex.exp (e x - Multiplicative.toAdd (κ g) / 2) = ((-r : ℝ) : ℂ)
    rw [sub_eq_add_neg, Complex.exp_add, hc, show Complex.exp (e x) = r from he.mapsTo hx]
    push_cast
    ring
  · obtain ⟨x, hx, hxz⟩ := he.surjOn (show Complex.exp (z + Multiplicative.toAdd (κ g) / 2) = r by
      rw [Complex.exp_add, hhalf, show Complex.exp z = ((-r : ℝ) : ℂ) from hz]
      push_cast
      ring)
    exact ⟨x, hx, by simp only [hxz]; ring⟩
  · show e (d g * θ x) - Multiplicative.toAdd (κ g) / 2 =
      (starRingEnd ℂ) (e x - Multiplicative.toAdd (κ g) / 2)
    rw [((h _ (h x hx).1.1).2 g).2, (h x hx).1.2, map_sub, map_div₀,
      Complex.conj_eq_neg_of_exp_eq_one (hper g)]
    simp only [map_ofNat]
    ring
  · show e (d a * x) - Multiplicative.toAdd (κ g) / 2 =
      Multiplicative.toAdd (κ a) + (e x - Multiplicative.toAdd (κ g) / 2)
    rw [((h x hx).2 a).2]
    ring

/-- There are exactly two Types: a torsor under `ℤ(1)` with an involution that inverts the action
has Type P or Type N. If `κ` identifies `K` with `ℤ(1)`, the group `K` acts freely through `d`,
the set `L` is the orbit of `x₁`, and `θ` preserves `L` and sends `d a * x₁` to `d a⁻¹ * θ x₁`,
then `L` is isomorphic, with complex conjugation, to a fibre of the exponential over a positive
real number or over a negative real number, according as `θ` has a fixed point in `L` or not. -/
theorem or_exists_neg (hd : Function.Injective d) (κ : K →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) (x₁ : M)
    (hL : ∀ x, x ∈ L ↔ ∃ a, d a * x₁ = x) (hθL : θ x₁ ∈ L)
    (hθ : ∀ a : K, θ (d a * x₁) = d a⁻¹ * θ x₁) :
    Complex.IsTypePTorsor d θ L ∨
      ∃ (r : ℝ) (κ : K →* Multiplicative ℂ) (e : M → ℂ), r < 0 ∧ Function.Injective κ ∧
        Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} ∧
        Set.BijOn e L {z | Complex.exp z = r} ∧
        ∀ x ∈ L, (θ x ∈ L ∧ e (θ x) = (starRingEnd ℂ) (e x)) ∧
          ∀ a : K, d a * x ∈ L ∧ e (d a * x) = Multiplicative.toAdd (κ a) + e x := by
  by_cases hfix : ∃ x ∈ L, θ x = x
  · obtain ⟨x, hx, hfx⟩ := hfix
    obtain ⟨b, rfl⟩ := (hL x).1 hx
    have h1 : θ x₁ = d (b * b) * x₁ := by
      have h2 := (hθ b).symm.trans hfx
      rw [map_mul, mul_assoc, ← h2, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    refine Or.inl (of_fixed hd κ hκ hκr (d b * x₁) (fun y => ?_) fun a => ?_)
    · rw [hL]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a * b⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a * b, by rw [map_mul, mul_assoc]⟩
    · have h3 : (a * b)⁻¹ * (b * b) = a⁻¹ * b := hκ (by
        rw [map_mul, map_inv, map_mul, map_mul, map_mul, map_inv, mul_inv, mul_assoc,
          inv_mul_cancel_left])
      rw [← mul_assoc, ← map_mul, hθ, h1, ← mul_assoc, ← map_mul, h3, map_mul, mul_assoc]
  · obtain ⟨e, he, h⟩ := Complex.exists_bijOn_exp_fiber_of_forall_ne hd κ hκ hκr x₁ hL hθL hθ
      (fun x hx hfx => hfix ⟨x, hx, hfx⟩) (r := -1) (by norm_num)
    exact Or.inr ⟨-1, κ, e, by norm_num, hκ, hκr, he, h⟩

/-- The type of a torsor with involution is an invariant of its isomorphism class: isomorphisms
`ε` of the groups that act and `φ` of the groups that contain the torsors, which carry the
action, the involution and the torsor of the first to those of the second, carry Type P to
Type P. -/
theorem of_mulEquiv {M' : Type*} [Group M'] {d' : K' →* M'} {θ' : M' → M'} {L' : Set M'}
    (ε : K ≃* K') (φ : M ≃* M') (hd : ∀ a, φ (d a) = d' (ε a))
    (hθ : ∀ x, φ (θ x) = θ' (φ x)) (hL : ∀ x, x ∈ L ↔ φ x ∈ L')
    (h : Complex.IsTypePTorsor d θ L) : Complex.IsTypePTorsor d' θ' L' := by
  obtain ⟨r, κ, e, hr, hκ, hκr, he, h⟩ := h
  have hφ : Set.BijOn φ.symm L' L :=
    ⟨fun y hy => (hL _).2 (by rwa [φ.apply_symm_apply]), φ.symm.injective.injOn,
      fun x hx => ⟨φ x, (hL x).1 hx, φ.symm_apply_apply x⟩⟩
  refine ⟨r, κ.comp ε.symm.toMonoidHom, e ∘ φ.symm, hr, hκ.comp ε.symm.injective, ?_,
    he.comp hφ, fun y hy => ?_⟩
  · rw [← hκr]
    exact ε.symm.surjective.range_comp κ
  · obtain ⟨x, rfl⟩ := φ.surjective y
    have hx : x ∈ L := (hL x).2 hy
    refine ⟨⟨?_, ?_⟩, fun a' => ?_⟩
    · rw [← hθ]
      exact (hL _).1 (h x hx).1.1
    · rw [← hθ]
      simpa using (h x hx).1.2
    · obtain ⟨a, rfl⟩ := ε.surjective a'
      rw [← hd, ← map_mul]
      exact ⟨(hL _).1 ((h x hx).2 a).1, by simpa using ((h x hx).2 a).2⟩

/-- A torsor with involution of Type P has no automorphism but the identity: an automorphism of
the torsor is the translation by an element of the group, and a translation that commutes with
the involution is trivial, since `a = -a` holds in `ℤ(1)` for `a = 0` only. -/
theorem eq_one_of_map_mul (h : Complex.IsTypePTorsor d θ L) {x : M} (hx : x ∈ L) {a : K}
    (ha : θ (d a * x) = d a * θ x) : a = 1 := by
  have h1 : a⁻¹ = a := h.injective (mul_right_cancel ((h.map_mul_of_mem hx a).symm.trans ha))
  obtain ⟨r, κ, e, -, hκ, -, -, -⟩ := h
  have h2 : Multiplicative.toAdd (κ a) = 0 := by
    have h3 := congrArg (fun b => Multiplicative.toAdd (κ b)) h1
    simp only [map_inv, toAdd_inv] at h3
    exact self_eq_neg.1 h3.symm
  exact hκ ((Multiplicative.toAdd.injective h2).trans (map_one κ).symm)

/-- The dual of a torsor of Type P has Type P: in a commutative group, with an involution that
is a homomorphism, the inverses of the elements of a torsor of Type P form a torsor of Type P,
isomorphic to the fibre of the exponential over `1 / r` when the torsor is isomorphic to the
fibre over `r`. -/
theorem inv {A : Type*} [CommGroup A] {d : K →* A} {θ : A →* A} {L : Set A}
    (h : Complex.IsTypePTorsor d θ L) : Complex.IsTypePTorsor d θ {x | x⁻¹ ∈ L} := by
  obtain ⟨r, κ, e, hr, hκ, hκr, he, h⟩ := h
  refine ⟨r⁻¹, κ, fun y => -e y⁻¹, inv_pos.2 hr, hκ, hκr, ⟨fun y hy => ?_, fun y hy z hz hyz => ?_,
    fun z hz => ?_⟩, fun y hy => ⟨⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩⟩
  · change Complex.exp (-e y⁻¹) = ((r⁻¹ : ℝ) : ℂ)
    rw [Complex.exp_neg, show Complex.exp (e y⁻¹) = r from he.mapsTo hy, Complex.ofReal_inv]
  · exact inv_injective (he.injOn hy hz (neg_injective hyz))
  · have hz' : Complex.exp z = ((r⁻¹ : ℝ) : ℂ) := hz
    obtain ⟨x, hx, hxz⟩ := he.surjOn (show Complex.exp (-z) = r by
      rw [Complex.exp_neg, hz', Complex.ofReal_inv, inv_inv])
    refine ⟨x⁻¹, show x⁻¹⁻¹ ∈ L by rwa [inv_inv], ?_⟩
    change -e x⁻¹⁻¹ = z
    rw [inv_inv, hxz, neg_neg]
  · change (θ y)⁻¹ ∈ L
    rw [← map_inv]
    exact (h _ hy).1.1
  · change -e (θ y)⁻¹ = (starRingEnd ℂ) (-e y⁻¹)
    rw [← map_inv, (h _ hy).1.2, map_neg]
  · change (d a * y)⁻¹ ∈ L
    rw [mul_inv, ← map_inv]
    exact ((h _ hy).2 a⁻¹).1
  · change -e (d a * y)⁻¹ = Multiplicative.toAdd (κ a) + -e y⁻¹
    rw [mul_inv, ← map_inv, ((h _ hy).2 a⁻¹).2, map_inv, toAdd_inv]
    ring

/-- The product of two torsors of Type P has Type P, and Type P is the Type of the unit: in a
commutative group, with an involution that is a homomorphism, the products `x * y` of the
elements of two torsors of Type P under the same group form a torsor of Type P. The set of the
products is the tensor product of the two torsors, since `(a • x) * y = x * (a • y)`, with the
product of the involutions. -/
theorem mul {A : Type*} [CommGroup A] {d : K →* A} {θ : A →* A} {L L' : Set A}
    (h : Complex.IsTypePTorsor d θ L) (h' : Complex.IsTypePTorsor d θ L') :
    Complex.IsTypePTorsor d θ (Set.image2 (fun x y => x * y) L L') := by
  obtain ⟨hd, ⟨κ, hκ, hκr⟩, x₀, hL, hθ⟩ := iff_exists_fixed.1 h
  obtain ⟨-, -, y₀, hL', hθ'⟩ := iff_exists_fixed.1 h'
  refine of_fixed hd κ hκ hκr (x₀ * y₀) (fun z => ⟨?_, ?_⟩) fun a => ?_
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := (hL x).1 hx
    obtain ⟨b, rfl⟩ := (hL' y).1 hy
    exact ⟨a * b, by rw [map_mul, mul_mul_mul_comm]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨d a * x₀, (hL _).2 ⟨a, rfl⟩, y₀, (hL' _).2 ⟨1, by rw [map_one, one_mul]⟩,
      (mul_assoc _ _ _)⟩
  · have h1 := hθ' 1
    rw [map_one, one_mul, inv_one, map_one, one_mul] at h1
    rw [← mul_assoc, map_mul, hθ, h1, mul_assoc]

/-- The Type of a product of two torsors with involution: the products of the elements of the
fibres of the exponential over two real numbers `r` and `r'` form the fibre over `r * r'`, a
torsor of Type P exactly when `r * r'` is positive. So the product of two torsors of Type N has
Type P, and the product of a torsor of Type P and a torsor of Type N does not. -/
theorem image2_exp_fiber_iff {d : K →* Multiplicative ℂ} (hd : Function.Injective d)
    (hdr : Set.range d = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) {r r' : ℝ} :
    Complex.IsTypePTorsor d
      (fun x : Multiplicative ℂ =>
        Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x)))
      (Set.image2 (fun x y => x * y)
        {z : Multiplicative ℂ | Complex.exp (Multiplicative.toAdd z) = r}
        {z : Multiplicative ℂ | Complex.exp (Multiplicative.toAdd z) = r'}) ↔ 0 < r * r' := by
  have hset : Set.image2 (fun x y => x * y)
      {z : Multiplicative ℂ | Complex.exp (Multiplicative.toAdd z) = r}
      {z : Multiplicative ℂ | Complex.exp (Multiplicative.toAdd z) = r'} =
      {z : Multiplicative ℂ | Complex.exp (Multiplicative.toAdd z) = ((r * r' : ℝ) : ℂ)} := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      show Complex.exp (Multiplicative.toAdd (x * y)) = ((r * r' : ℝ) : ℂ)
      rw [toAdd_mul, Complex.exp_add, show Complex.exp (Multiplicative.toAdd x) = r from hx,
        show Complex.exp (Multiplicative.toAdd y) = r' from hy, Complex.ofReal_mul]
    · intro hz
      have hz' : Complex.exp (Multiplicative.toAdd z) = ((r * r' : ℝ) : ℂ) := hz
      have hrc : (r : ℂ) ≠ 0 := fun h0 => Complex.exp_ne_zero _
        (hz'.trans (by rw [Complex.ofReal_mul, h0, zero_mul]))
      refine ⟨Multiplicative.ofAdd (Complex.log r), Complex.exp_log hrc,
        Multiplicative.ofAdd (Multiplicative.toAdd z - Complex.log r), ?_, ?_⟩
      · show Complex.exp (Multiplicative.toAdd z - Complex.log r) = r'
        rw [Complex.exp_sub, hz', Complex.exp_log hrc, Complex.ofReal_mul]
        field_simp
      · show Multiplicative.ofAdd (Complex.log r) *
          Multiplicative.ofAdd (Multiplicative.toAdd z - Complex.log r) = z
        rw [← ofAdd_add, add_sub_cancel]
        rfl
  rw [hset]
  exact exp_fiber_iff hd hdr

end Complex.IsTypePTorsor

/-! ### The target: the sphere spectrum and the Anderson dual with the real structure `γ` -/

namespace GSpectrum

open CategoryTheory Matrix StiefelThom

/-- If the generator of `ℤ/2` acts by the inversion on all homotopy groups of a `ℤ/2`-spectrum,
it does so on all homotopy groups of its suspension. -/
theorem homotopyGroupMap_actMap_suspension_of_inv (X : GSpectrum.{0} ℤˣ)
    (h : ∀ (k : ℤ) (z : X.toSequentialSpectrum.homotopyGroup k),
      SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) k z = z⁻¹) (k : ℤ)
    (z : X.suspension.toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap (X.suspension.actMap (-1)) k z = z⁻¹ := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = j + 1 := ⟨k - 1, by ring⟩
  obtain ⟨x, rfl⟩ := (X.toSequentialSpectrum.suspensionHomotopyGroupEquiv j).surjective z
  rw [suspension_actMap]
  exact (SequentialSpectrum.Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv (X.actMap (-1)) j
    x).trans ((congrArg _ (h j x)).trans (map_inv _ x))

/-- If the generator of `ℤ/2` acts by the inversion on all homotopy groups of a `ℤ/2`-spectrum,
it does so on all homotopy groups of its iterated suspensions. -/
theorem homotopyGroupMap_actMap_iterate_suspension_of_inv (X : GSpectrum.{0} ℤˣ)
    (h : ∀ (k : ℤ) (z : X.toSequentialSpectrum.homotopyGroup k),
      SequentialSpectrum.Hom.homotopyGroupMap (X.actMap (-1)) k z = z⁻¹) (j : ℕ) :
    ∀ (k : ℤ) (z : (suspension^[j] X).toSequentialSpectrum.homotopyGroup k),
      SequentialSpectrum.Hom.homotopyGroupMap ((suspension^[j] X).actMap (-1)) k z = z⁻¹ := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact homotopyGroupMap_actMap_suspension_of_inv _ ih

/-- On every homotopy group of a spectrum with the real structure `γ`, suspended `j` times, the
generator of `ℤ/2` acts by the inversion. -/
theorem homotopyGroupMap_actMap_iterate_suspension_gammaTwist_trivial (J : SequentialSpectrum.{0})
    (j : ℕ) (k : ℤ)
    (z : (suspension^[j] (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap
      ((suspension^[j] (gammaTwist ((trivial ℤˣ).obj J))).actMap (-1)) k z = z⁻¹ :=
  homotopyGroupMap_actMap_iterate_suspension_of_inv _
    (fun k z => homotopyGroupMap_actHom_gammaTwist_trivial J k z) j k z

/-- The iterated suspensions of a spectrum with the trivial involution have the trivial
involution. -/
theorem actMap_iterate_suspension_trivial (J : SequentialSpectrum.{0}) (j : ℕ) (g : ℤˣ) :
    (suspension^[j] ((trivial ℤˣ).obj J)).actMap g = 𝟙 _ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', suspension_actMap, ih]
    exact SequentialSpectrum.hom_ext fun n z => by
      induction z using Quot.ind
      rfl

/-- The underlying spectrum of `Σʲ (J^γ)`, for `J` the spectrum `Iℤ(1)`, is `Σʲ Iℤ(1)`. -/
theorem isAndersonDual_iterate_suspension_gammaTwist_trivial {J : SequentialSpectrum.{0}}
    (hJ : J.IsAndersonDual 0) (j : ℕ) :
    (suspension^[j] (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum.IsAndersonDual j := by
  induction j with
  | zero =>
    exact hJ.of_iso (Localization.isoOfHom SequentialSpectrum.toHomotopyCategory
      SequentialSpectrum.weakEquivalences J.loopUnit J.weakEquivalences_loopUnit)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := ih.suspension
    rwa [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h

/-! ### The value of an equivariant map on a class -/

namespace Hom

variable {A Y : GSpectrum.{0} ℤˣ}

/-- The value of the zero map on a class fixed by the involution has Type P, when `π_{m+1}` of the
target is `ℤ(1)` with the generator of `ℤ/2` acting by the inversion: the lifts of `s` to the
homotopy fibre `A × ΩY` of the zero map are the translates of the distinguished lift by the
classes of `π_m (ΩY) = π_{m+1} Y`, and the generator fixes the distinguished lift and inverts
those classes, as complex conjugation does on `exp⁻¹(1) = ℤ(1)`. -/
theorem hasTypePAt_zero (m : ℤ) (s : A.toSequentialSpectrum.homotopyGroup m)
    (κ : Y.toSequentialSpectrum.homotopyGroup (m + 1) →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    (hinv : ∀ z : Y.toSequentialSpectrum.homotopyGroup (m + 1),
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) (m + 1) z = z⁻¹)
    (hs : SequentialSpectrum.Hom.homotopyGroupMap (A.actMap (-1)) m s = s) :
    (0 : A ⟶ Y).HasTypePAt m s := by
  refine (Complex.IsTypePTorsor.comp_mulEquiv
    (Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).symm).1 ?_
  refine Complex.IsTypePTorsor.of_fixed
    (d := SequentialSpectrum.fiberBoundary (Hom.hom (0 : A ⟶ Y)) m)
    (SequentialSpectrum.fiberBoundary_zero_injective A.toSequentialSpectrum
      Y.toSequentialSpectrum m) κ hκ hκr
    (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberZeroSection
      A.toSequentialSpectrum Y.toSequentialSpectrum) m s)
    (fun x => ⟨fun hx => ?_, ?_⟩) (fun a => ?_)
  · obtain ⟨w, hw, -⟩ := SequentialSpectrum.existsUnique_fiberBoundary_mul_fiberZeroSection
      m s x hx
    exact ⟨w, hw⟩
  · rintro ⟨a, rfl⟩
    exact (SequentialSpectrum.homotopyGroupMap_fiberProj_fiberBoundary_mul _ m a _).trans
      (SequentialSpectrum.homotopyGroupMap_fiberProj_fiberZeroSection _ m s)
  · exact (SequentialSpectrum.homotopyGroupMap_fiberMap_fiberBoundary_mul m _ _ _ a _).trans
      (congrArg₂ (fun u v => SequentialSpectrum.fiberBoundary _ m u * v) (hinv a)
        ((SequentialSpectrum.homotopyGroupMap_fiberMap_fiberZeroSection _ _ _ m s).trans
          (congrArg _ hs)))

/-- A positive example for maps that need not be null-homotopic: every equivariant map `p` that
is trivial on `π_{m+1}` of its source has a value of Type P on the trivial class of `π_m`, the
class of the empty manifold, when `π_{m+1}` of the target is `ℤ(1)` with the generator of `ℤ/2`
acting by the inversion. The classes of the homotopy fibre over the trivial class are the image
of `π_{m+1} Y`, a copy of `ℤ(1)`, and the involution fixes the trivial one, as complex
conjugation fixes the point `0` of `exp⁻¹(1) = ℤ(1)`. -/
theorem hasTypePAt_one (p : A ⟶ Y) (m : ℤ)
    (hp : ∀ v : A.toSequentialSpectrum.homotopyGroup (m + 1),
      SequentialSpectrum.Hom.homotopyGroupMap p.hom (m + 1) v = 1)
    (κ : Y.toSequentialSpectrum.homotopyGroup (m + 1) →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    (hinv : ∀ z : Y.toSequentialSpectrum.homotopyGroup (m + 1),
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) (m + 1) z = z⁻¹) :
    p.HasTypePAt m 1 := by
  refine (Complex.IsTypePTorsor.comp_mulEquiv
    (Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).symm).1 ?_
  refine Complex.IsTypePTorsor.of_fixed
    (d := SequentialSpectrum.fiberBoundary p.hom m)
    (SequentialSpectrum.fiberBoundary_injective_of_forall_eq_one p.hom m hp) κ hκ hκr 1
    (fun x => ⟨fun hx => ?_, ?_⟩) (fun a => ?_)
  · obtain ⟨w, hw⟩ := SequentialSpectrum.exists_fiberBoundary_eq p.hom m x hx
    exact ⟨w, by rw [mul_one, hw]⟩
  · rintro ⟨a, rfl⟩
    rw [mul_one]
    exact SequentialSpectrum.homotopyGroupMap_fiberProj_fiberBoundary p.hom m a
  · exact (SequentialSpectrum.homotopyGroupMap_fiberMap_fiberBoundary_mul m _ _ _ a _).trans
      (congrArg₂ (fun u v => SequentialSpectrum.fiberBoundary _ m u * v) (hinv a) (map_one _))

/-- An example with no hypothesis: the value of the zero map into `Σʲ⁺¹` of the sphere spectrum
with the real structure `γ`, on the trivial class of `π_j` of any `ℤ/2`-spectrum, has Type P.
Its torsor is `π_{j+1} (Σʲ⁺¹ S^γ) = π_0 S = ℤ`, on which the generator of `ℤ/2` acts by the
sign. -/
theorem hasTypePAt_zero_sphere (A : GSpectrum.{0} ℤˣ) (j : ℕ) :
    (0 : A ⟶ suspension^[j + 1] (gammaTwist ((trivial ℤˣ).obj
      SequentialSpectrum.sphereSpectrum.{0}))).HasTypePAt (j : ℤ) 1 := by
  have h := exists_injective_range_eq_iterate_suspension_gammaTwist_trivial
    SequentialSpectrum.exists_injective_range_eq_sphereSpectrum (j + 1)
  rw [Nat.cast_succ] at h
  obtain ⟨κ, hκ, hκr⟩ := h
  exact hasTypePAt_zero (j : ℤ) 1 κ hκ hκr
    (fun z => homotopyGroupMap_actMap_iterate_suspension_gammaTwist_trivial _ (j + 1) _ z)
    (map_one _)

/-- The value of an equivariant map on a class that it does not send to the trivial class does
not have Type P: no class of the homotopy fibre lies over it, so the torsor is empty. -/
theorem not_hasTypePAt_of_ne_one (p : A ⟶ Y) (m : ℤ)
    (s : A.toSequentialSpectrum.homotopyGroup m)
    (hs : SequentialSpectrum.Hom.homotopyGroupMap p.hom m s ≠ 1) : ¬ p.HasTypePAt m s := fun h => by
  obtain ⟨x, hx⟩ := h.nonempty
  exact hs ((congrArg _ (Eq.symm hx)).trans
    (SequentialSpectrum.homotopyGroupMap_fiberProj_comp p.hom m x))

/-- If the value of an equivariant map on some class has Type P, the generator of `ℤ/2` inverts
the group `π_{m+1}` of the target, as complex conjugation negates `ℤ(1)`. -/
theorem homotopyGroupMap_actMap_of_hasTypePAt {p : A ⟶ Y} {m : ℤ}
    {s : A.toSequentialSpectrum.homotopyGroup m} (h : p.HasTypePAt m s)
    (z : Y.toSequentialSpectrum.homotopyGroup (m + 1)) :
    SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) (m + 1) z = z⁻¹ := by
  have key := h.inv_of_map_mul
    (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.loopMap (Y.actMap (-1))) m)
    (fun a x _ => by
      rw [map_mul, ← SequentialSpectrum.Hom.homotopyGroupMap_comp,
        ← SequentialSpectrum.Hom.homotopyGroupMap_comp]
      exact congrArg (· * _) (DFunLike.congr_fun (congrArg
        (fun f => SequentialSpectrum.Hom.homotopyGroupMap f m)
        (SequentialSpectrum.fiberIncl_fiberMap (A.actMap (-1)) (Y.actMap (-1)) _)) a))
    ((Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).symm z)
  have h2 := SequentialSpectrum.loopHomotopyGroupEquiv_homotopyGroupMap (Y.actMap (-1)) m
    ((Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).symm z)
  rw [key, map_inv, MulEquiv.apply_symm_apply] at h2
  exact h2.symm

/-- With an involution of the target that acts trivially on `π_{m+1}`, no value has Type P: the
involution of a torsor of Type P is not trivial. -/
theorem not_hasTypePAt_of_forall_actMap_eq (p : A ⟶ Y) (m : ℤ)
    (s : A.toSequentialSpectrum.homotopyGroup m)
    (hY : ∀ z : Y.toSequentialSpectrum.homotopyGroup (m + 1),
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) (m + 1) z = z) :
    ¬ p.HasTypePAt m s := fun h => by
  have hinv := fun z => (hY z).symm.trans (homotopyGroupMap_actMap_of_hasTypePAt h z)
  obtain ⟨r, κ, e, -, hκ, hκr, -, -⟩ := h
  obtain ⟨a, ha⟩ : (Multiplicative.ofAdd (2 * (Real.pi : ℂ) * Complex.I)) ∈ Set.range κ := by
    rw [hκr]
    exact Complex.exp_two_pi_mul_I
  have h1 := hinv (Y.toSequentialSpectrum.loopHomotopyGroupEquiv m a)
  rw [← map_inv] at h1
  have h2 := congrArg κ ((Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).injective h1)
  rw [map_inv, ha] at h2
  have h3 : (2 * (Real.pi : ℂ) * Complex.I) = -(2 * (Real.pi : ℂ) * Complex.I) :=
    congrArg Multiplicative.toAdd h2
  have h4 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  exact h4 (by linear_combination h3 / 2)

/-- The same zero map into the sphere spectrum with the trivial involution in place of the real
structure `γ` does not have Type P on any class. -/
theorem not_hasTypePAt_sphere_trivial (A : GSpectrum.{0} ℤˣ) (j : ℕ)
    (p : A ⟶ suspension^[j + 1] ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}))
    (s : A.toSequentialSpectrum.homotopyGroup (j : ℤ)) : ¬ p.HasTypePAt (j : ℤ) s :=
  not_hasTypePAt_of_forall_actMap_eq p (j : ℤ) s fun z => by
    rw [actMap_iterate_suspension_trivial]
    exact SequentialSpectrum.Hom.homotopyGroupMap_id _ z

/-- A class on which the value of an equivariant map has Type P is fixed by the involution: the
involution of the torsor covers the action of the generator of `ℤ/2` on the class, and it has a
fixed point. -/
theorem homotopyGroupMap_actMap_eq_of_hasTypePAt {p : A ⟶ Y} {m : ℤ}
    {s : A.toSequentialSpectrum.homotopyGroup m} (h : p.HasTypePAt m s) :
    SequentialSpectrum.Hom.homotopyGroupMap (A.actMap (-1)) m s = s := by
  obtain ⟨x, ⟨hx, hfix⟩, -⟩ := Complex.IsTypePTorsor.existsUnique_fixed h
  have h1 := SequentialSpectrum.homotopyGroupMap_fiberProj_fiberMap m (A.actMap (-1))
    (Y.actMap (-1)) (SequentialSpectrum.hom_ext fun n x => (p.hom_act n (-1) x).symm) x
  rw [← (show _ = s from hx)]
  exact h1.symm.trans (congrArg _ hfix)

/-- The value of an equivariant map on a class has Type P exactly when the class has a lift to
the homotopy fibre that the involution fixes, the group `π_m (ΩY)` being `ℤ(1)` and acting freely,
with the involution turning the action of a class of `π_m (ΩY)` on the fixed lift into the action
of its inverse: the lifts of the class are then the translates of the fixed one. -/
theorem hasTypePAt_iff_exists_fixed (p : A ⟶ Y) (m : ℤ)
    (s : A.toSequentialSpectrum.homotopyGroup m) :
    p.HasTypePAt m s ↔
      Function.Injective
        (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m) ∧
      (∃ κ : Y.toSequentialSpectrum.loop.homotopyGroup m →* Multiplicative ℂ,
        Function.Injective κ ∧
          Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) ∧
      ∃ x₀ : (SequentialSpectrum.fiber p.hom).homotopyGroup m,
        SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p.hom) m x₀ = s ∧
        ∀ a : Y.toSequentialSpectrum.loop.homotopyGroup m,
          SequentialSpectrum.Hom.homotopyGroupMap (p.fiberAct (-1)) m
            (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m a *
              x₀) =
            SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m a⁻¹ *
              x₀ := by
  constructor
  · intro hP
    obtain ⟨hd, hκ, x₀, hL, hθ⟩ := Complex.IsTypePTorsor.iff_exists_fixed.1 hP
    exact ⟨hd, hκ, x₀, (hL x₀).2 ⟨1, by rw [map_one, one_mul]⟩, hθ⟩
  · rintro ⟨hd, hκ, x₀, hx₀, hθ⟩
    refine Complex.IsTypePTorsor.iff_exists_fixed.2 ⟨hd, hκ, x₀, fun x => ⟨fun hx => ?_, ?_⟩, hθ⟩
    · obtain ⟨w, hw⟩ := SequentialSpectrum.exists_fiberBoundary_mul_eq p.hom m
        (hx₀.trans (Eq.symm hx))
      exact ⟨(Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).symm w, hw⟩
    · rintro ⟨a, rfl⟩
      have h1 := SequentialSpectrum.homotopyGroupMap_fiberProj_fiberBoundary_mul p.hom m
        (Y.toSequentialSpectrum.loopHomotopyGroupEquiv m a) x₀
      have h2 : SequentialSpectrum.fiberBoundary p.hom m
          (Y.toSequentialSpectrum.loopHomotopyGroupEquiv m a) =
            SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m a :=
        congrArg (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m)
          ((Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).symm_apply_apply a)
      rw [h2] at h1
      exact h1.trans hx₀

/-- No equivariant map into a `ℤ/2`-spectrum whose group `π_{m+1}` is trivial has a value of
Type P: that group is not isomorphic to `ℤ(1)`. -/
theorem not_hasTypePAt_of_forall_eq_one (p : A ⟶ Y) (m : ℤ)
    (s : A.toSequentialSpectrum.homotopyGroup m)
    (hY : ∀ z : Y.toSequentialSpectrum.homotopyGroup (m + 1), z = 1) : ¬ p.HasTypePAt m s := by
  rintro ⟨r, κ, e, -, -, hκr, -, -⟩
  obtain ⟨a, ha⟩ : Multiplicative.ofAdd (2 * (Real.pi : ℂ) * Complex.I) ∈ Set.range κ := by
    rw [hκr]
    exact Complex.exp_two_pi_mul_I
  have h2 : κ a = 1 := (congrArg κ ((Y.toSequentialSpectrum.loopHomotopyGroupEquiv m).injective
    ((hY _).trans (hY _).symm))).trans (map_one κ)
  exact Complex.two_pi_I_ne_zero (congrArg Multiplicative.toAdd (ha.symm.trans h2))

/-- The Type of the value of an equivariant map does not depend on the model of the map: in a
commutative square `p ≫ b = a ≫ p'` of equivariant maps whose sides `a` and `b` are Borel weak
equivalences, the value of `p` on a class `s` has Type P if and only if the value of `p'` on the
image of `s` under `a` has Type P. -/
theorem hasTypePAt_iff_of_comp_eq {A' Y' : GSpectrum.{0} ℤˣ} {p : A ⟶ Y} {p' : A' ⟶ Y'}
    (a : A ⟶ A') (b : Y ⟶ Y') (h : p ≫ b = a ≫ p')
    (ha : GSpectrum.borelWeakEquivalences ℤˣ a) (hb : GSpectrum.borelWeakEquivalences ℤˣ b)
    (m : ℤ) (s : A.toSequentialSpectrum.homotopyGroup m) :
    p.HasTypePAt m s ↔
      p'.HasTypePAt m (SequentialSpectrum.Hom.homotopyGroupMap a.hom m s) := by
  have h' : p.hom ≫ b.hom = a.hom ≫ p'.hom := congrArg GSpectrum.Hom.hom h
  let φ := MulEquiv.ofBijective
    (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberMap a.hom b.hom h') m)
    (SequentialSpectrum.weakEquivalences_fiberMap a.hom b.hom h' ha hb m)
  let ε := MulEquiv.ofBijective
    (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.loopMap b.hom) m)
    ((SequentialSpectrum.weakEquivalences_loopMap_iff b.hom).2 hb m)
  have hd : ∀ w, φ (SequentialSpectrum.Hom.homotopyGroupMap
      (SequentialSpectrum.fiberIncl p.hom) m w) =
      SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p'.hom) m (ε w) :=
    fun w => by
      change SequentialSpectrum.Hom.homotopyGroupMap _ m
        (SequentialSpectrum.Hom.homotopyGroupMap _ m w) =
          SequentialSpectrum.Hom.homotopyGroupMap _ m
            (SequentialSpectrum.Hom.homotopyGroupMap _ m w)
      rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp,
        ← SequentialSpectrum.Hom.homotopyGroupMap_comp, SequentialSpectrum.fiberIncl_fiberMap]
  have hθ : ∀ x, φ (SequentialSpectrum.Hom.homotopyGroupMap (p.fiberAct (-1)) m x) =
      SequentialSpectrum.Hom.homotopyGroupMap (p'.fiberAct (-1)) m (φ x) := fun x => by
    change SequentialSpectrum.Hom.homotopyGroupMap _ m
      (SequentialSpectrum.Hom.homotopyGroupMap _ m x) =
        SequentialSpectrum.Hom.homotopyGroupMap _ m
          (SequentialSpectrum.Hom.homotopyGroupMap _ m x)
    rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp,
      ← SequentialSpectrum.Hom.homotopyGroupMap_comp]
    refine DFunLike.congr_fun (congrArg (fun f => SequentialSpectrum.Hom.homotopyGroupMap f m)
      (SequentialSpectrum.hom_ext fun n q => ?_)) x
    exact ContinuousMap.MappingFiber.ext (a.hom_act n (-1) q.1.1)
      fun r => b.hom_act n (-1) (q.1.2 r)
  have hL : ∀ x, x ∈ {x | SequentialSpectrum.Hom.homotopyGroupMap
      (SequentialSpectrum.fiberProj p.hom) m x = s} ↔
      φ x ∈ {x | SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p'.hom)
        m x = SequentialSpectrum.Hom.homotopyGroupMap a.hom m s} := fun x => by
    have h1 := SequentialSpectrum.homotopyGroupMap_fiberProj_fiberMap m a.hom b.hom h' x
    exact ⟨fun hx => h1.trans (congrArg _ hx), fun hx => (ha m).1 (h1.symm.trans hx)⟩
  exact ⟨fun hP => Complex.IsTypePTorsor.of_mulEquiv ε φ hd hθ hL hP,
    fun hP => Complex.IsTypePTorsor.of_mulEquiv ε.symm φ.symm
      (fun w => φ.injective (by rw [φ.apply_symm_apply, hd, ε.apply_symm_apply]))
      (fun x => φ.injective (by rw [φ.apply_symm_apply, hθ, φ.apply_symm_apply]))
      (fun x => by rw [hL, φ.apply_symm_apply]) hP⟩

/-- The value of the zero map into `Σʲ⁺¹` of the sphere spectrum with the real structure `γ` on a
class of `π_j` has Type P exactly when the involution fixes the class: the involution of the
torsor of lifts of `s` takes it to the torsor of lifts of the image of `s`. -/
theorem hasTypePAt_zero_sphere_iff (A : GSpectrum.{0} ℤˣ) (j : ℕ)
    (s : A.toSequentialSpectrum.homotopyGroup (j : ℤ)) :
    (0 : A ⟶ suspension^[j + 1] (gammaTwist ((trivial ℤˣ).obj
      SequentialSpectrum.sphereSpectrum.{0}))).HasTypePAt (j : ℤ) s ↔
      SequentialSpectrum.Hom.homotopyGroupMap (A.actMap (-1)) (j : ℤ) s = s := by
  refine ⟨homotopyGroupMap_actMap_eq_of_hasTypePAt, fun hs => ?_⟩
  have h := exists_injective_range_eq_iterate_suspension_gammaTwist_trivial
    SequentialSpectrum.exists_injective_range_eq_sphereSpectrum (j + 1)
  rw [Nat.cast_succ] at h
  obtain ⟨κ, hκ, hκr⟩ := h
  exact hasTypePAt_zero (j : ℤ) s κ hκ hκr
    (fun z => homotopyGroupMap_actMap_iterate_suspension_gammaTwist_trivial _ (j + 1) _ z) hs

/-- A value of Type P has no monodromy: if the value of an equivariant map `p : A → Y` on a class
`s` has Type P, then `p` is trivial on `π_m (ΩA)`, that is, on `π_{m+1} A`. The classes of the
homotopy fibre over `s` are a torsor for the cokernel of this homomorphism, and Type P asks for a
torsor for the whole group `π_m (ΩY)`. -/
theorem homotopyGroupMap_loopMap_eq_one_of_hasTypePAt {p : A ⟶ Y} {m : ℤ}
    {s : A.toSequentialSpectrum.homotopyGroup m} (h : p.HasTypePAt m s)
    (v : A.toSequentialSpectrum.loop.homotopyGroup m) :
    SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.loopMap p.hom) m v = 1 :=
  Complex.IsTypePTorsor.injective h
    ((SequentialSpectrum.homotopyGroupMap_loopMap_comp p.hom m v).trans (map_one _).symm)

/-- When an equivariant map `p : A → Y` is trivial on `π_m (ΩA)`, so that the family of the
representatives of a class `s` has no monodromy, and `π_m (ΩY)` is `ℤ(1)`, the value of `p` on
`s` has Type P exactly when a class of the homotopy fibre over `s` exists on which the involution
turns the action of each element of `π_m (ΩY)` into the action of its inverse: the classes over
`s` are then a torsor for `π_m (ΩY)`, and that class is the fixed point of its involution. -/
theorem hasTypePAt_iff_of_homotopyGroupMap_loopMap_eq_one (p : A ⟶ Y) (m : ℤ)
    (s : A.toSequentialSpectrum.homotopyGroup m)
    (hp : ∀ v : A.toSequentialSpectrum.loop.homotopyGroup m,
      SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.loopMap p.hom) m v = 1)
    (κ : Y.toSequentialSpectrum.loop.homotopyGroup m →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) :
    p.HasTypePAt m s ↔
      ∃ x₀ : (SequentialSpectrum.fiber p.hom).homotopyGroup m,
        SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p.hom) m x₀ = s ∧
        ∀ a : Y.toSequentialSpectrum.loop.homotopyGroup m,
          SequentialSpectrum.Hom.homotopyGroupMap (p.fiberAct (-1)) m
            (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m a *
              x₀) =
            SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m a⁻¹ *
              x₀ := by
  rw [hasTypePAt_iff_exists_fixed]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ⟨κ, hκ, hκr⟩, h⟩⟩
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  obtain ⟨v, rfl⟩ := SequentialSpectrum.exists_homotopyGroupMap_loopMap_eq p.hom m w hw
  exact hp v

/-- The identity map has no value of Type P: the family of the representatives of any class has
the whole group `π_m (ΩY)` as its monodromy, so that the classes of the homotopy fibre over the
class are not a torsor for a group isomorphic to `ℤ(1)`. -/
theorem not_hasTypePAt_id (Y : GSpectrum.{0} ℤˣ) (m : ℤ)
    (s : Y.toSequentialSpectrum.homotopyGroup m) : ¬ (𝟙 Y : Y ⟶ Y).HasTypePAt m s := by
  intro h
  have h1 : ∀ v : Y.toSequentialSpectrum.loop.homotopyGroup m, v = 1 := fun v => by
    have h2 := homotopyGroupMap_loopMap_eq_one_of_hasTypePAt h v
    have h3 : SequentialSpectrum.loopMap (𝟙 Y : Y ⟶ Y).hom = 𝟙 _ :=
      SequentialSpectrum.hom_ext fun n x => rfl
    rw [h3, SequentialSpectrum.Hom.homotopyGroupMap_id] at h2
    exact h2
  obtain ⟨r, κ, e, -, -, hκr, -, -⟩ := h
  obtain ⟨a, ha⟩ : Multiplicative.ofAdd (2 * (Real.pi : ℂ) * Complex.I) ∈ Set.range κ := by
    rw [hκr]
    exact Complex.exp_two_pi_mul_I
  exact Complex.two_pi_I_ne_zero
    (congrArg Multiplicative.toAdd (ha.symm.trans ((congrArg κ (h1 a)).trans (map_one κ))))

/-- The Type of the value of an equivariant map does not change along an equivariant homotopy:
if `p` and `q` are the evaluations at the times `0` and `1` of an equivariant map `H : A → Y^I`
into the path spectrum, then the value of `p` on a class `s` has Type P if and only if the value
of `q` on `s` has Type P. -/
theorem hasTypePAt_iff_of_homotopy {p q : A ⟶ Y} (H : A ⟶ Y.pathSpectrum)
    (h0 : H ≫ Y.pathEval 0 = p) (h1 : H ≫ Y.pathEval 1 = q) (m : ℤ)
    (s : A.toSequentialSpectrum.homotopyGroup m) : p.HasTypePAt m s ↔ q.HasTypePAt m s := by
  have hW : ∀ t, GSpectrum.borelWeakEquivalences ℤˣ (Y.pathEval t) := fun t =>
    (GSpectrum.borelWeakEquivalences ℤˣ).of_precomp Y.pathConst (Y.pathEval t)
      Y.borelWeakEquivalences_pathConst
      (by rw [pathConst_pathEval]; exact (GSpectrum.borelWeakEquivalences ℤˣ).id_mem Y)
  have hA : GSpectrum.borelWeakEquivalences ℤˣ (𝟙 A) :=
    (GSpectrum.borelWeakEquivalences ℤˣ).id_mem A
  have hs : SequentialSpectrum.Hom.homotopyGroupMap (𝟙 A : A ⟶ A).hom m s = s :=
    SequentialSpectrum.Hom.homotopyGroupMap_id _ s
  have e0 := hasTypePAt_iff_of_comp_eq (p := H) (p' := p) (𝟙 A) (Y.pathEval 0)
    (h0.trans (Category.id_comp p).symm) hA (hW 0) m s
  have e1 := hasTypePAt_iff_of_comp_eq (p := H) (p' := q) (𝟙 A) (Y.pathEval 1)
    (h1.trans (Category.id_comp q).symm) hA (hW 1) m s
  rw [hs] at e0 e1
  exact e0.symm.trans e1

/-- The special setting of the definition holds by itself when every class of `π_m (ΩA)`, that
is, of `π_{m+1} A`, has finite order: the group `ℤ(1)` has no element of finite order other than
zero, so that `p` is trivial on `π_m (ΩA)`. This is the case of a single manifold, where `A` is a
suspension of the sphere spectrum, and of the universal family of spheres over `BH_{m+1}` for a
compact group `H`. The value of `p` on `s` then has Type P exactly when a class of the homotopy
fibre over `s` exists on which the involution turns the action of each element of `π_m (ΩY)`
into the action of its inverse. -/
theorem hasTypePAt_iff_of_isOfFinOrder (p : A ⟶ Y) (m : ℤ)
    (s : A.toSequentialSpectrum.homotopyGroup m)
    (hA : ∀ v : A.toSequentialSpectrum.loop.homotopyGroup m, IsOfFinOrder v)
    (κ : Y.toSequentialSpectrum.loop.homotopyGroup m →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) :
    p.HasTypePAt m s ↔
      ∃ x₀ : (SequentialSpectrum.fiber p.hom).homotopyGroup m,
        SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p.hom) m x₀ = s ∧
        ∀ a : Y.toSequentialSpectrum.loop.homotopyGroup m,
          SequentialSpectrum.Hom.homotopyGroupMap (p.fiberAct (-1)) m
            (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m a *
              x₀) =
            SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m a⁻¹ *
              x₀ := by
  refine hasTypePAt_iff_of_homotopyGroupMap_loopMap_eq_one p m s (fun v => hκ ?_) κ hκ hκr
  obtain ⟨k, hk, hv⟩ := isOfFinOrder_iff_pow_eq_one.1 (hA v)
  have h1 : κ (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.loopMap p.hom) m v) ^ k
      = 1 := by
    rw [← map_pow, ← map_pow, hv, map_one, map_one]
  have h2 : (k : ℂ) * Multiplicative.toAdd
      (κ (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.loopMap p.hom) m v)) = 0 := by
    have h3 := congrArg Multiplicative.toAdd h1
    rwa [toAdd_pow, toAdd_one, nsmul_eq_mul] at h3
  have h4 : Multiplicative.toAdd
      (κ (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.loopMap p.hom) m v)) = 0 :=
    (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hk.ne')
  rw [map_one]
  exact Multiplicative.toAdd.injective h4

/-- The orientation of the manifold does not matter: the value of `p` on the inverse of a class
`s` is the dual of the torsor that is the value of `p` on `s`, and it has Type P exactly when
the value on `s` has Type P. -/
theorem hasTypePAt_inv_iff (p : A ⟶ Y) (m : ℤ) (s : A.toSequentialSpectrum.homotopyGroup m) :
    p.HasTypePAt m s⁻¹ ↔ p.HasTypePAt m s := by
  have key : ∀ t : A.toSequentialSpectrum.homotopyGroup m,
      p.HasTypePAt m t → p.HasTypePAt m t⁻¹ := fun t h => by
    have h' := Complex.IsTypePTorsor.inv h
    have hL : {x : (SequentialSpectrum.fiber p.hom).homotopyGroup m |
        x⁻¹ ∈ {x | SequentialSpectrum.Hom.homotopyGroupMap
          (SequentialSpectrum.fiberProj p.hom) m x = t}} =
        {x | SequentialSpectrum.Hom.homotopyGroupMap
          (SequentialSpectrum.fiberProj p.hom) m x = t⁻¹} := by
      ext x
      change SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p.hom) m x⁻¹ =
        t ↔ SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p.hom) m x = t⁻¹
      rw [map_inv, inv_eq_iff_eq_inv]
    rw [hL] at h'
    exact h'
  exact ⟨fun h => by simpa using key _ h, key s⟩

end Hom

end GSpectrum

/-! ### The partition function on the sphere -/

namespace SymmetryType.StabilizationSanity

open CategoryTheory Matrix StiefelThom SymmetryType.Stabilization

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

omit [NeZero n] in
/-- The class of the fibre sphere of the universal family of spheres is fixed by the involution:
the value on it of the zero map into `Σᵐ⁺¹` of the sphere spectrum with the real structure `γ`
has Type P, which by `GSpectrum.Hom.hasTypePAt_zero_sphere_iff` says that the involution fixes the
class. -/
theorem hasTypePAt_zero_sphereClass (k : ℕ) :
    (0 : reflectionSpectrum (sign (T.extendedRep (k + 1))) (rotation (T.extendedRep (k + 1)))
        (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k) ⟶
      GSpectrum.suspension^[n + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
        SequentialSpectrum.sphereSpectrum.{0}))).HasTypePAt (n + k : ℕ) (T.sphereClass k) :=
  (GSpectrum.Hom.hasTypePAt_zero_sphere_iff _ (n + k) (T.sphereClass k)).2
    (T.homotopyGroupMap_actMap_sphereClass k)

omit [NeZero n] in
/-- The class of the fibre sphere of the universal family of spheres is not trivial: the map that
forgets the point of the base `BH_{m+1}^β` takes the fibre sphere, and each of its suspensions,
onto the disc with its boundary collapsed, injectively away from the boundary of the cube
(`StiefelThom.fibreClass_ne_one`). So the partition function on the sphere is read at a class
other than the trivial one, the class of the empty manifold, on which every map without monodromy
into a target with `π_{m+1} = ℤ(1)`, inverted by the involution, has a value of Type P
(`GSpectrum.Hom.hasTypePAt_one`). -/
theorem sphereClass_ne_one (k : ℕ) : T.sphereClass k ≠ 1 :=
  fibreClass_ne_one _ _

omit [NeZero n] in
/-- The class of the fibre sphere of the universal family of spheres has infinite order: its
powers are pairwise different. The collapse of the base `BH_{m+1}^β` to a point takes it to the
fundamental class of the sphere `Sᵐ`, a generator of an infinite cyclic group. -/
theorem injective_zpow_sphereClass (k : ℕ) :
    Function.Injective fun j : ℤ => T.sphereClass k ^ j :=
  injective_zpow_fibreClass _ _

omit [NeZero n] in
/-- The class of the fibre sphere of the universal family of spheres is not a square, as the
fundamental class of the sphere `Sᵐ` is not: it is neither the trivial class nor the square of a
class. For the Euler class of the sign representation the squares are the classes with a value
of Type P (`GSpectrum.Hom.hasTypePAt_eulerSign_iff`). -/
theorem not_exists_mul_self_eq_sphereClass (k : ℕ) :
    ¬ ∃ b, b * b = T.sphereClass k :=
  not_exists_mul_self_eq_fibreClass _ _

/-- A class that vanishes on the universal family of spheres has Type P on the sphere, when the
group `π_{m+1}` of the target is `ℤ(1)` with the generator of `ℤ/2` acting by the inversion: the
zero map represents the class on the family, the class of the fibre sphere is fixed by the
involution, and the value of the zero map on it is `GSpectrum.Hom.hasTypePAt_zero`. In the
source these classes are the points of the fibre of the last map of (7.32), the theories with
positive partition function on the sphere. -/
theorem hasTypePOnSphere_of_comp_eq_zero (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y)
    (hF : (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map 0)
    (κ : Y.toSequentialSpectrum.homotopyGroup ((n + k : ℕ) + 1) →* Multiplicative ℂ)
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    (hinv : ∀ z : Y.toSequentialSpectrum.homotopyGroup ((n + k : ℕ) + 1),
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) ((n + k : ℕ) + 1) z = z⁻¹) :
    T.HasTypePOnSphere k F :=
  ⟨_, Y, 𝟙 _, 0, 𝟙 Y, T.sphereClass k, MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _,
    by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id, hF],
    SequentialSpectrum.Hom.homotopyGroupMap_id _ _,
    GSpectrum.Hom.hasTypePAt_zero (n + k : ℕ) (T.sphereClass k) κ hκ hκr hinv
      (T.homotopyGroupMap_actMap_sphereClass k)⟩

/-- For the class of a map `f` of `ℤ/2`-spectra the partition function on the sphere is read from
`f` itself: if the value of the composite of the collapse map of the universal family of spheres
with `f` on the class of the fibre sphere has Type P, then the class of `f` has Type P on the
sphere. -/
theorem hasTypePOnSphere_map_of_hasTypePAt (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (f : T.equivariantMadsenTillmannSuspension k ⟶ Y)
    (h : (T.sphereFamily k ≫ f).HasTypePAt (n + k : ℕ) (T.sphereClass k)) :
    T.HasTypePOnSphere k ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f) :=
  ⟨_, Y, 𝟙 _, T.sphereFamily k ≫ f, 𝟙 Y, T.sphereClass k, MorphismProperty.id_mem _ _,
    MorphismProperty.id_mem _ _, by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id, Functor.map_comp],
    SequentialSpectrum.Hom.homotopyGroupMap_id _ _, h⟩

/-- The representatives that are models of a map `f` of `ℤ/2`-spectra give the answer of `f`
itself: for Borel weak equivalences `w : A' → Σᵐ (BH_{m+1}^β)₊` and `v : Y → Y'` and the class `s`
that `w` takes to the class of the fibre sphere, the value on `s` of any equivariant map
`p : A' → Y'` that is equivariantly homotopic to the composite of `w`, the collapse map of the
universal family of spheres, `f` and `v` has Type P exactly when the value of the composite of the
collapse map with `f` on the class of the fibre sphere has Type P. -/
theorem hasTypePAt_iff_hasTypePAt_sphereFamily_comp (k : ℕ) {Y A' Y' : GSpectrum.{0} ℤˣ}
    (f : T.equivariantMadsenTillmannSuspension k ⟶ Y)
    (w : A' ⟶ reflectionSpectrum (sign (T.extendedRep (k + 1)))
      (rotation (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k))
    (v : Y ⟶ Y') (hw : GSpectrum.borelWeakEquivalences ℤˣ w)
    (hv : GSpectrum.borelWeakEquivalences ℤˣ v)
    (s : A'.toSequentialSpectrum.homotopyGroup (n + k : ℕ))
    (hs : SequentialSpectrum.Hom.homotopyGroupMap w.hom (n + k : ℕ) s = T.sphereClass k)
    (p : A' ⟶ Y') (K : A' ⟶ Y'.pathSpectrum) (h0 : K ≫ Y'.pathEval 0 = p)
    (h1 : K ≫ Y'.pathEval 1 = w ≫ T.sphereFamily k ≫ f ≫ v) :
    p.HasTypePAt (n + k : ℕ) s ↔
      (T.sphereFamily k ≫ f).HasTypePAt (n + k : ℕ) (T.sphereClass k) := by
  rw [GSpectrum.Hom.hasTypePAt_iff_of_homotopy K h0 h1 (n + k : ℕ) s]
  have h1 := GSpectrum.Hom.hasTypePAt_iff_of_comp_eq (p := w ≫ T.sphereFamily k ≫ f ≫ v)
    (p' := (T.sphereFamily k ≫ f) ≫ v) w (𝟙 Y') (by rw [Category.comp_id, Category.assoc])
    hw (MorphismProperty.id_mem _ _) (n + k : ℕ) s
  have h2 := GSpectrum.Hom.hasTypePAt_iff_of_comp_eq (p := T.sphereFamily k ≫ f)
    (p' := (T.sphereFamily k ≫ f) ≫ v) (𝟙 _) v (by rw [Category.id_comp])
    (MorphismProperty.id_mem _ _) hv (n + k : ℕ) (T.sphereClass k)
  rw [hs] at h1
  rw [GSpectrum.id_hom, SequentialSpectrum.Hom.homotopyGroupMap_id] at h2
  exact h1.trans h2.symm

/-- An example with no hypothesis: every class of maps from `Σᵐ MTH_m^β` into `Σᵐ⁺¹` of the
sphere spectrum with the real structure `γ` that vanishes on the universal family of spheres has
Type P on the sphere; so do the zero class and the restrictions of the classes of maps out of
`MTH^β`. -/
theorem hasTypePOnSphere_sphere_of_comp_eq_zero (k : ℕ)
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k)
      (GSpectrum.suspension^[n + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
        SequentialSpectrum.sphereSpectrum.{0}))))
    (hF : (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map 0) :
    T.HasTypePOnSphere k F := by
  have h := GSpectrum.exists_injective_range_eq_iterate_suspension_gammaTwist_trivial
    SequentialSpectrum.exists_injective_range_eq_sphereSpectrum (n + k + 1)
  rw [Nat.cast_succ] at h
  obtain ⟨κ, hκ, hκr⟩ := h
  exact hasTypePOnSphere_of_comp_eq_zero T k F hF κ hκ hκr
    (fun z => GSpectrum.homotopyGroupMap_actMap_iterate_suspension_gammaTwist_trivial _
      (n + k + 1) _ z)

/-- The zero class into `Σᵐ⁺¹` of the sphere spectrum with the real structure `γ` has Type P on
the sphere. -/
theorem hasTypePOnSphere_sphere_zero (k : ℕ) :
    T.HasTypePOnSphere k
      (0 : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k)
        (GSpectrum.suspension^[n + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
          SequentialSpectrum.sphereSpectrum.{0})))) :=
  hasTypePOnSphere_sphere_of_comp_eq_zero T k 0 (by rw [Limits.comp_zero, Functor.map_zero])

/-- Stable classes have Type P on the sphere, with no hypothesis on the target: every class of
maps from `Σᵐ MTH_m^β` into `Σᵐ⁺¹` of the sphere spectrum with the real structure `γ` that is the
restriction of a class of maps out of `MTH^β` has Type P on the sphere. -/
theorem hasTypePOnSphere_sphere_equivariantRestriction (k : ℕ)
    (G : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann
      (GSpectrum.suspension^[n + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
        SequentialSpectrum.sphereSpectrum.{0})))) :
    T.HasTypePOnSphere k (T.equivariantRestriction k _ G) :=
  hasTypePOnSphere_sphere_of_comp_eq_zero T k _
    ((map_sphereFamily_comp_equivariantRestriction T k _ G).trans (Functor.map_zero _ _ _).symm)

variable {J : SequentialSpectrum.{0}}

/-- For the Anderson dual with its real structure as the target, a class that vanishes on the
universal family of spheres has Type P on the sphere. -/
theorem hasTypePOnSphere_andersonDual_of_comp_eq_zero (hJ : J.IsAndersonDual 0) (k : ℕ)
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k)
      (GSpectrum.suspension^[n + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj J))))
    (hF : (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map 0) :
    T.HasTypePOnSphere k F := by
  have hA := GSpectrum.isAndersonDual_iterate_suspension_gammaTwist_trivial hJ (n + k + 1)
  rw [Nat.cast_succ] at hA
  obtain ⟨κ, hκ, hκr⟩ := hA.exists_injective_range_eq
  exact hasTypePOnSphere_of_comp_eq_zero T k F hF κ hκ hκr
    (fun z => GSpectrum.homotopyGroupMap_actMap_iterate_suspension_gammaTwist_trivial J
      (n + k + 1) _ z)

/-- Freed–Hopkins, Theorem 7.30, the half "stable implies Type P": every class of maps
`Σᵐ MTH_m^β → Σᵐ⁺¹ Iℤ(1)^γ` that is the restriction of a class of maps out of `MTH^β` has
partition function of Type P on the sphere. -/
theorem hasTypePOnSphere_equivariantRestriction (hJ : J.IsAndersonDual 0) (k : ℕ)
    (G : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann
      (GSpectrum.suspension^[n + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj J)))) :
    T.HasTypePOnSphere k (T.equivariantRestriction k _ G) :=
  hasTypePOnSphere_andersonDual_of_comp_eq_zero T hJ k _
    ((map_sphereFamily_comp_equivariantRestriction T k _ G).trans (Functor.map_zero _ _ _).symm)

/-- The restriction map of Corollary 7.33 takes its values in the classes with partition function
of Type P on the sphere. -/
theorem mapsTo_equivariantRestriction (hJ : J.IsAndersonDual 0) :
    Set.MapsTo
      (T.equivariantRestriction 0
        (GSpectrum.suspension^[n + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj J))))
      Set.univ {F | T.HasTypePOnSphere 0 F} := fun φ _ =>
  hasTypePOnSphere_equivariantRestriction T hJ 0 φ

/-- The zero class `Σᵐ MTH_m^β → Σᵐ⁺¹ Iℤ(1)^γ` has partition function of Type P on the sphere:
its torsor is `ℤ(1)` itself, with complex conjugation. -/
theorem hasTypePOnSphere_zero (hJ : J.IsAndersonDual 0) (k : ℕ) :
    T.HasTypePOnSphere k
      (0 : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k)
        (GSpectrum.suspension^[n + k + 1]
          (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj J)))) :=
  hasTypePOnSphere_andersonDual_of_comp_eq_zero T hJ k 0
    (by rw [Limits.comp_zero, Functor.map_zero])

/-- A class with Type P on the sphere is trivial on the class of the sphere: if `F` is the class
of a map `f` of `ℤ/2`-spectra and has Type P on the sphere, then `f`, applied to the class of the
sphere `Sᵐ` in `π_m (Σᵐ MTH_m^β)` (the image of the class of the fibre sphere under the collapse
map of the universal family), is the trivial element of `π_m` of the target: a torsor of Type P
is not empty, and a null-homotopy of `f` on the sphere shows that its class there is trivial. -/
theorem homotopyGroupMap_sphereClass_eq_one_of_hasTypePOnSphere (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (f : T.equivariantMadsenTillmannSuspension k ⟶ Y)
    (h : T.HasTypePOnSphere k ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f)) :
    SequentialSpectrum.Hom.homotopyGroupMap (GSpectrum.Hom.hom (T.sphereFamily k ≫ f))
      (n + k : ℕ) (T.sphereClass k) = 1 := by
  obtain ⟨A', Y', w, p, v, s, -, hv, hp, hs, h⟩ := h
  obtain ⟨x, hx⟩ := h.nonempty
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp] at hp
  have h1 := DFunLike.congr_fun (GSpectrum.homotopyGroupMap_eq_of_map_eq hp (n + k : ℕ))
    (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p.hom) (n + k : ℕ) x)
  rw [SequentialSpectrum.homotopyGroupMap_fiberProj_comp] at h1
  have h2 : SequentialSpectrum.Hom.homotopyGroupMap v.hom (n + k : ℕ)
      (SequentialSpectrum.Hom.homotopyGroupMap (GSpectrum.Hom.hom (T.sphereFamily k ≫ f))
        (n + k : ℕ) (T.sphereClass k)) = 1 := by
    rw [h1, ← hs, ← (show _ = s from hx)]
    simp only [GSpectrum.comp_hom, SequentialSpectrum.Hom.homotopyGroupMap_comp]
  exact (hv (n + k : ℕ)).1 (h2.trans (map_one _).symm)

/-- A class of a map that is not trivial on the class of the sphere does not have Type P on the
sphere: there is no null-homotopy on the sphere, so the torsor is empty. -/
theorem not_hasTypePOnSphere_map_of_ne_one (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (f : T.equivariantMadsenTillmannSuspension k ⟶ Y)
    (hf : SequentialSpectrum.Hom.homotopyGroupMap (GSpectrum.Hom.hom (T.sphereFamily k ≫ f))
      (n + k : ℕ) (T.sphereClass k) ≠ 1) :
    ¬ T.HasTypePOnSphere k ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f) := fun h =>
  hf (homotopyGroupMap_sphereClass_eq_one_of_hasTypePOnSphere T k f h)

/-- If some class into `Y` has Type P on the sphere, the generator of `ℤ/2` inverts the group
`π_{m+1} Y`, as complex conjugation negates `ℤ(1)`. -/
theorem homotopyGroupMap_actMap_of_hasTypePOnSphere (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    {F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y}
    (h : T.HasTypePOnSphere k F)
    (z : Y.toSequentialSpectrum.homotopyGroup ((n + k : ℕ) + 1)) :
    SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) ((n + k : ℕ) + 1) z = z⁻¹ := by
  obtain ⟨A', Y', w, p, v, s, -, hv, -, -, h⟩ := h
  have h1 := GSpectrum.Hom.homotopyGroupMap_actMap_of_hasTypePAt h
    (SequentialSpectrum.Hom.homotopyGroupMap v.hom ((n + k : ℕ) + 1) z)
  have h2 : Y.actMap (-1) ≫ v.hom = v.hom ≫ Y'.actMap (-1) :=
    SequentialSpectrum.hom_ext fun q x => v.hom_act q (-1) x
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, ← h2,
    SequentialSpectrum.Hom.homotopyGroupMap_comp, ← map_inv] at h1
  exact (hv ((n + k : ℕ) + 1)).1 h1

/-- With the trivial involution on the target in place of the real structure `γ`, no class has
Type P on the sphere, whatever the spectrum `J`: the involution of a torsor of Type P is not
trivial. -/
theorem not_hasTypePOnSphere_trivial (k : ℕ) (J : SequentialSpectrum.{0})
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k)
      (GSpectrum.suspension^[n + k + 1] ((GSpectrum.trivial ℤˣ).obj J))) :
    ¬ T.HasTypePOnSphere k F := fun h => by
  obtain ⟨A', Y', w, p, v, s, -, hv, -, -, h'⟩ := id h
  refine GSpectrum.Hom.not_hasTypePAt_of_forall_actMap_eq p _ s (fun z' => ?_) h'
  obtain ⟨z, rfl⟩ := (hv ((n + k : ℕ) + 1)).2 z'
  have h2 : (GSpectrum.suspension^[n + k + 1] ((GSpectrum.trivial ℤˣ).obj J)).actMap (-1) ≫
      v.hom = v.hom ≫ Y'.actMap (-1) :=
    SequentialSpectrum.hom_ext fun q x => v.hom_act q (-1) x
  rw [GSpectrum.actMap_iterate_suspension_trivial, Category.id_comp] at h2
  exact (SequentialSpectrum.Hom.homotopyGroupMap_comp v.hom (Y'.actMap (-1)) _ z).symm.trans
    (congrArg (fun f => SequentialSpectrum.Hom.homotopyGroupMap f _ z) h2.symm)

end SymmetryType.StabilizationSanity

/-! ### Independence of the representative -/

namespace GSpectrum

open CategoryTheory Matrix StiefelThom

namespace Hom

/-- The Type of the value of a class of maps of Borel `ℤ/2`-spectra on a class of homotopy does
not depend on the maps that represent it. Let `Φ : R → Y` be a morphism of the homotopy category
`ho Sh_{ℤ/2}` and let `p₁ : A₁ → Y₁` and `p₂ : A₂ → Y₂` be two equivariant maps that represent
it: there are Borel weak equivalences `wᵢ : Aᵢ → R` and `vᵢ : Y → Yᵢ` such that `pᵢ` is, in
`ho Sh_{ℤ/2}`, the composite of `wᵢ`, `Φ` and `vᵢ`. If classes `s₁` of `π_m A₁` and `s₂` of
`π_m A₂` have the same image in `π_m R`, then the value of `p₁` on `s₁` has Type P if and only
if the value of `p₂` on `s₂` has Type P. The two representatives are joined by a chain of
equivariant homotopies and of Borel weak equivalences of the sources, along which the Type does
not change. -/
theorem hasTypePAt_iff_of_map_eq {R Y A₁ Y₁ A₂ Y₂ : GSpectrum.{0} ℤˣ}
    (Φ : BorelHomotopyClasses R Y) {w₁ : A₁ ⟶ R} {p₁ : A₁ ⟶ Y₁} {v₁ : Y ⟶ Y₁} {w₂ : A₂ ⟶ R}
    {p₂ : A₂ ⟶ Y₂} {v₂ : Y ⟶ Y₂} (hw₁ : borelWeakEquivalences ℤˣ w₁)
    (hv₁ : borelWeakEquivalences ℤˣ v₁) (hw₂ : borelWeakEquivalences ℤˣ w₂)
    (hv₂ : borelWeakEquivalences ℤˣ v₂)
    (h₁ : (toBorelHomotopyCategory ℤˣ).map p₁ =
      (toBorelHomotopyCategory ℤˣ).map w₁ ≫ Φ ≫ (toBorelHomotopyCategory ℤˣ).map v₁)
    (h₂ : (toBorelHomotopyCategory ℤˣ).map p₂ =
      (toBorelHomotopyCategory ℤˣ).map w₂ ≫ Φ ≫ (toBorelHomotopyCategory ℤˣ).map v₂)
    (m : ℤ) (s₁ : A₁.toSequentialSpectrum.homotopyGroup m)
    (s₂ : A₂.toSequentialSpectrum.homotopyGroup m)
    (hs : SequentialSpectrum.Hom.homotopyGroupMap w₁.hom m s₁ =
      SequentialSpectrum.Hom.homotopyGroupMap w₂.hom m s₂) :
    p₁.HasTypePAt m s₁ ↔ p₂.HasTypePAt m s₂ := by
  have hstep : ∀ {Y' : GSpectrum.{0} ℤˣ} (s₀ : R.toSequentialSpectrum.homotopyGroup m)
      (ρ ξ : Roof R Y'), Roof.Step ρ ξ →
      ((∀ s, SequentialSpectrum.Hom.homotopyGroupMap ρ.back.hom m s = s₀ →
          ρ.fwd.HasTypePAt m s) ↔
        ∀ s, SequentialSpectrum.Hom.homotopyGroupMap ξ.back.hom m s = s₀ →
          ξ.fwd.HasTypePAt m s) := by
    intro Y' s₀ ρ ξ h
    cases h with
    | refine w hw p t ht =>
      have key (s' : _) : (t ≫ p).HasTypePAt m s' ↔
          p.HasTypePAt m (SequentialSpectrum.Hom.homotopyGroupMap t.hom m s') :=
        hasTypePAt_iff_of_comp_eq t (𝟙 Y') (Category.comp_id _) ht
          ((borelWeakEquivalences ℤˣ).id_mem Y') m s'
      constructor
      · intro h s' hs'
        exact (key s').2 (h _
          ((SequentialSpectrum.Hom.homotopyGroupMap_comp t.hom w.hom m s').symm.trans hs'))
      · intro h s hs
        obtain ⟨s', rfl⟩ := (ht m).2 s
        exact (key s').1 (h s'
          ((SequentialSpectrum.Hom.homotopyGroupMap_comp t.hom w.hom m s').trans hs))
    | homotopy w hw H =>
      have key (i : unitInterval) (s : _) :
          H.HasTypePAt m s ↔ (H ≫ Y'.pathEval i).HasTypePAt m s := by
        have h := hasTypePAt_iff_of_comp_eq (p := H) (p' := H ≫ Y'.pathEval i) (𝟙 _)
          (Y'.pathEval i) (Category.id_comp _).symm ((borelWeakEquivalences ℤˣ).id_mem _)
          (borelWeakEquivalences_pathEval Y' i) m s
        rwa [id_hom, SequentialSpectrum.Hom.homotopyGroupMap_id] at h
      exact forall_congr' fun s => imp_congr_right fun _ => (key 0 s).symm.trans (key 1 s)
  obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq Φ
  have key : ∀ {A' Y' : GSpectrum.{0} ℤˣ} {w : A' ⟶ R} {p : A' ⟶ Y'} {v : Y ⟶ Y'}
      (hw : borelWeakEquivalences ℤˣ w) (_ : borelWeakEquivalences ℤˣ v)
      (_ : (toBorelHomotopyCategory ℤˣ).map p =
        (toBorelHomotopyCategory ℤˣ).map w ≫ ρ.toHom ≫ (toBorelHomotopyCategory ℤˣ).map v)
      (s : A'.toSequentialSpectrum.homotopyGroup m),
      p.HasTypePAt m s ↔ ∀ s', SequentialSpectrum.Hom.homotopyGroupMap ρ.back.hom m s' =
        SequentialSpectrum.Hom.homotopyGroupMap w.hom m s → ρ.fwd.HasTypePAt m s' := by
    intro A' Y' w p v hw hv h s
    have e : (⟨A', w, hw, p⟩ : Roof R Y').toHom = (ρ.comp v).toHom :=
      (Roof.toHom_eq_iff _ _).2 (h.trans (congrArg _
        ((Category.assoc _ _ _).trans (congrArg _ (Functor.map_comp _ _ _).symm))))
    have h1 := Roof.iff_of_toHom_eq (P := fun ξ : Roof R Y' => ∀ s',
        SequentialSpectrum.Hom.homotopyGroupMap ξ.back.hom m s' =
          SequentialSpectrum.Hom.homotopyGroupMap w.hom m s → ξ.fwd.HasTypePAt m s')
      (hstep _) e
    have h2 : p.HasTypePAt m s ↔ ∀ s', SequentialSpectrum.Hom.homotopyGroupMap w.hom m s' =
        SequentialSpectrum.Hom.homotopyGroupMap w.hom m s → p.HasTypePAt m s' :=
      ⟨fun hp s' hs' => (hw m).1 hs' ▸ hp, fun hp => hp s rfl⟩
    have h3 (s' : ρ.apex.toSequentialSpectrum.homotopyGroup m) :
        ρ.fwd.HasTypePAt m s' ↔ (ρ.fwd ≫ v).HasTypePAt m s' := by
      have h := hasTypePAt_iff_of_comp_eq (p := ρ.fwd) (p' := ρ.fwd ≫ v) (𝟙 _) v
        (Category.id_comp _).symm ((borelWeakEquivalences ℤˣ).id_mem _) hv m s'
      rwa [id_hom, SequentialSpectrum.Hom.homotopyGroupMap_id] at h
    exact h2.trans (h1.trans (forall_congr' fun s' => imp_congr_right fun _ => (h3 s').symm))
  rw [key hw₁ hv₁ h₁ s₁, key hw₂ hv₂ h₂ s₂, hs]

end Hom

end GSpectrum

namespace SymmetryType.StabilizationSanity

open CategoryTheory Matrix StiefelThom SymmetryType.Stabilization

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The partition function on the sphere does not depend on the representative: if an
equivariant map `p : A' → Y'` with Borel weak equivalences `w` and `v` represents the composite
of `w`, the collapse map of the universal family of spheres, the class `F` and `v`, and `s` is
a class of `π_m A'` over the class of the fibre sphere, then `F` has Type P on the sphere if
and only if the value of `p` on `s` has Type P. -/
theorem hasTypePOnSphere_iff_hasTypePAt (k : ℕ) {Y A' Y' : GSpectrum.{0} ℤˣ}
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y)
    {w : A' ⟶ reflectionSpectrum (sign (T.extendedRep (k + 1)))
      (rotation (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k)}
    {p : A' ⟶ Y'} {v : Y ⟶ Y'} (hw : GSpectrum.borelWeakEquivalences ℤˣ w)
    (hv : GSpectrum.borelWeakEquivalences ℤˣ v)
    (hp : (GSpectrum.toBorelHomotopyCategory ℤˣ).map p =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map w ≫
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F ≫
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map v)
    (s : A'.toSequentialSpectrum.homotopyGroup (n + k : ℕ))
    (hs : SequentialSpectrum.Hom.homotopyGroupMap w.hom (n + k : ℕ) s = T.sphereClass k) :
    T.HasTypePOnSphere k F ↔ p.HasTypePAt (n + k : ℕ) s := by
  constructor
  · rintro ⟨A'', Y'', w', p', v', s', hw', hv', hp', hs', h⟩
    exact (GSpectrum.Hom.hasTypePAt_iff_of_map_eq
      ((GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F) hw' hv' hw hv
      (by rw [hp', Category.assoc]) (by rw [hp, Category.assoc]) _ s' s (hs'.trans hs.symm)).1 h
  · exact fun h => ⟨A', Y', w, p, v, s, hw, hv, hp, hs, h⟩

/-- A class `F` has Type P on the sphere if and only if the value of every representative of
`F` on the universal family of spheres has Type P on the class over the fibre sphere; and every
class has such a representative, so the condition on all of them is not empty. -/
theorem hasTypePOnSphere_iff_forall_hasTypePAt (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y) :
    T.HasTypePOnSphere k F ↔
      ∀ (A' Y' : GSpectrum.{0} ℤˣ)
        (w : A' ⟶ reflectionSpectrum (sign (T.extendedRep (k + 1)))
          (rotation (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1))) false
            (n + k))
        (p : A' ⟶ Y') (v : Y ⟶ Y') (s : A'.toSequentialSpectrum.homotopyGroup (n + k : ℕ)),
        GSpectrum.borelWeakEquivalences ℤˣ w → GSpectrum.borelWeakEquivalences ℤˣ v →
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map p =
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map w ≫
            (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F ≫
              (GSpectrum.toBorelHomotopyCategory ℤˣ).map v →
        SequentialSpectrum.Hom.homotopyGroupMap w.hom (n + k : ℕ) s = T.sphereClass k →
        p.HasTypePAt (n + k : ℕ) s := by
  constructor
  · intro h A' Y' w p v s hw hv hp hs
    exact (hasTypePOnSphere_iff_hasTypePAt T k F hw hv hp s hs).1 h
  · intro h
    obtain ⟨ρ, hρ⟩ := GSpectrum.Roof.exists_toHom_eq
      ((GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F)
    obtain ⟨s, hs⟩ := (ρ.back_mem (n + k : ℕ)).2 (T.sphereClass k)
    have hp : (GSpectrum.toBorelHomotopyCategory ℤˣ).map ρ.fwd =
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map ρ.back ≫
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F ≫
            (GSpectrum.toBorelHomotopyCategory ℤˣ).map (𝟙 Y) := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact (GSpectrum.Roof.toHom_eq_iff ρ _).1 hρ
    exact ⟨ρ.apex, Y, ρ.back, ρ.fwd, 𝟙 Y, s, ρ.back_mem,
      (GSpectrum.borelWeakEquivalences ℤˣ).id_mem Y, hp, hs,
      h ρ.apex Y ρ.back ρ.fwd (𝟙 Y) s ρ.back_mem
        ((GSpectrum.borelWeakEquivalences ℤˣ).id_mem Y) hp hs⟩

/-- For the class of an equivariant map `f : Σᵐ MTH_m^β → Y`, the partition function on the
sphere is the value of the composite of the collapse map of the universal family of spheres
with `f` on the class of the fibre sphere: the class of `f` has Type P on the sphere if and only
if that value has Type P. -/
theorem hasTypePOnSphere_map_iff (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (f : T.equivariantMadsenTillmannSuspension k ⟶ Y) :
    T.HasTypePOnSphere k ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f) ↔
      (T.sphereFamily k ≫ f).HasTypePAt (n + k : ℕ) (T.sphereClass k) :=
  hasTypePOnSphere_iff_hasTypePAt T k _ ((GSpectrum.borelWeakEquivalences ℤˣ).id_mem _)
    ((GSpectrum.borelWeakEquivalences ℤˣ).id_mem _)
    (by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id, Functor.map_comp])
    (T.sphereClass k) (SequentialSpectrum.Hom.homotopyGroupMap_id _ _)

/-- The partition function on the sphere is read at a class that is not trivial: if `F` has
Type P on the sphere, then in every representative of `F` on the universal family of spheres the
class `s` over the class of the fibre sphere has a value of Type P, and `s` is not the trivial
class, the class of the empty manifold, on which every map without monodromy into a target with
`π_{m+1} = ℤ(1)`, inverted by the involution, has a value of Type P
(`GSpectrum.Hom.hasTypePAt_one`); its powers are pairwise different and it is not a square, as
the fundamental class of the sphere `Sᵐ`, to which the collapse of the base of the family takes
the class of the fibre sphere. For the Euler class of the sign representation the classes with a
value of Type P are the squares (`GSpectrum.Hom.hasTypePAt_eulerSign_iff`). -/
theorem hasTypePAt_and_ne_one_of_hasTypePOnSphere (k : ℕ) {Y A' Y' : GSpectrum.{0} ℤˣ}
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y)
    {w : A' ⟶ reflectionSpectrum (sign (T.extendedRep (k + 1)))
      (rotation (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k)}
    {p : A' ⟶ Y'} {v : Y ⟶ Y'} (hw : GSpectrum.borelWeakEquivalences ℤˣ w)
    (hv : GSpectrum.borelWeakEquivalences ℤˣ v)
    (hp : (GSpectrum.toBorelHomotopyCategory ℤˣ).map p =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map w ≫
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F ≫
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map v)
    (s : A'.toSequentialSpectrum.homotopyGroup (n + k : ℕ))
    (hs : SequentialSpectrum.Hom.homotopyGroupMap w.hom (n + k : ℕ) s = T.sphereClass k)
    (h : T.HasTypePOnSphere k F) :
    p.HasTypePAt (n + k : ℕ) s ∧ s ≠ 1 ∧ (Function.Injective fun j : ℤ => s ^ j) ∧
      ¬ ∃ b, b * b = s := by
  refine ⟨(hasTypePOnSphere_iff_hasTypePAt T k F hw hv hp s hs).1 h, ?_, ?_, ?_⟩
  · rintro rfl
    exact sphereClass_ne_one T k (hs.symm.trans (map_one _))
  · intro j j' hjj
    refine injective_zpow_sphereClass T k ?_
    change T.sphereClass k ^ j = T.sphereClass k ^ j'
    rw [← hs, ← map_zpow, ← map_zpow]
    exact congrArg _ hjj
  · rintro ⟨b, rfl⟩
    exact not_exists_mul_self_eq_sphereClass T k ⟨_, (map_mul _ b b).symm.trans hs⟩

/-! #### The symmetry types `SO(3)` and `O(n)` -/

/-- The symmetry type `SO(3)` with its tower `SO(3) ⊂ SO(4) ⊂ ⋯`, as in Example 7.35: the zero
class into `Σᵐ⁺¹` of the sphere spectrum has Type P on the sphere `Sᵐ`, `m = 3 + k`, when the
target has the real structure `γ`, and not when its involution is trivial. -/
theorem hasTypePOnSphere_special_three (k : ℕ) :
    (Stabilization.special 3).HasTypePOnSphere k
        (0 : GSpectrum.BorelHomotopyClasses
          ((Stabilization.special 3).equivariantMadsenTillmannSuspension k)
          (GSpectrum.suspension^[3 + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
            SequentialSpectrum.sphereSpectrum.{0})))) ∧
      ¬ (Stabilization.special 3).HasTypePOnSphere k
        (0 : GSpectrum.BorelHomotopyClasses
          ((Stabilization.special 3).equivariantMadsenTillmannSuspension k)
          (GSpectrum.suspension^[3 + k + 1] ((GSpectrum.trivial ℤˣ).obj
            SequentialSpectrum.sphereSpectrum.{0}))) :=
  ⟨hasTypePOnSphere_sphere_zero _ k, not_hasTypePOnSphere_trivial _ k _ 0⟩

/-- The symmetry type `O(n)` with its tower `O(n) ⊂ O(n + 1) ⊂ ⋯`: every class restricted from
`MTO^β` to `Σⁿ MTO_n^β` with values in `Σⁿ⁺¹` of the sphere spectrum with the real structure `γ`
has Type P on the sphere `Sⁿ`. -/
theorem mapsTo_equivariantRestriction_full :
    Set.MapsTo ((Stabilization.full n).equivariantRestriction 0
        (GSpectrum.suspension^[n + 0 + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
          SequentialSpectrum.sphereSpectrum.{0}))))
      Set.univ {F | (Stabilization.full n).HasTypePOnSphere 0 F} := fun φ _ =>
  hasTypePOnSphere_sphere_equivariantRestriction _ 0 φ

end SymmetryType.StabilizationSanity

/-! ### The Euler class of the sign representation: values of Type P and of Type N -/

namespace GSpectrum

open CategoryTheory SequentialSpectrum

/-- The torsor with involution that the Euler class `J → J ∧ S^σ`, `x ↦ [x, 1/2]`, of the sign
representation assigns to a class `s` of `π_m J`, for a spectrum `J` with `π_m J ≅ ℤ(1)` and the
trivial involution: the lifts of `s` to the homotopy fibre, with the involution followed by the
action of the inverse of the class of `s` in `π_m (Ω (J ∧ S^σ)) ≅ π_m J`, have Type P. The
fixed point is the null-homotopy of the Euler class through the lower half of the circle, which
the involution takes to the null-homotopy through the upper half; the two differ by the class
of `s`. So the value on a square has Type P (`Complex.IsTypePTorsor.translate_mul_self_iff`),
and the value on a class that is not a square is a torsor with involution of Type N, isomorphic
to a fibre of the exponential over a negative real number with complex conjugation
(`Complex.IsTypePTorsor.not_and_exists_neg_of_translate`, with the converse
`Complex.IsTypePTorsor.translate_of_exists_neg`). -/
theorem isTypePTorsor_eulerSign_translate (J : SequentialSpectrum.{0}) (m : ℤ)
    (hJ : ∃ κ : J.homotopyGroup m →* Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    (s : J.homotopyGroup m) :
    Complex.IsTypePTorsor
      ((fiberIncl (eulerSign ((trivial ℤˣ).obj J)).hom).homotopyGroupMap m)
      (fun x => (fiberIncl (eulerSign ((trivial ℤˣ).obj J)).hom).homotopyGroupMap m
          (J.loopUnit.homotopyGroupMap m s)⁻¹ *
        ((eulerSign ((trivial ℤˣ).obj J)).fiberAct (-1)).homotopyGroupMap m x)
      {x | (fiberProj (eulerSign ((trivial ℤˣ).obj J)).hom).homotopyGroupMap m x = s} := by
  obtain ⟨κ, hκ, hκr⟩ := hJ
  have H : ∀ c : J.homotopyGroup m, c * c = 1 → c = 1 :=
    Complex.eq_one_of_mul_self_eq_one_of_injective κ hκ
  obtain ⟨κ', hκ', hκr'⟩ := Complex.exists_injective_range_eq_of_mulEquiv
    (MulEquiv.ofBijective (J.loopUnit.homotopyGroupMap m) (J.weakEquivalences_loopUnit m))
    ⟨κ, hκ, hκr⟩
  have key : Complex.IsTypePTorsor ((fiberIncl (eulerMap J)).homotopyGroupMap m)
      (fun x => (fiberIncl (eulerMap J)).homotopyGroupMap m (J.loopUnit.homotopyGroupMap m s)⁻¹ *
        (eulerFiberAct J).homotopyGroupMap m x)
      {x | (fiberProj (eulerMap J)).homotopyGroupMap m x = s} := by
    refine Complex.IsTypePTorsor.of_fixed (injective_homotopyGroupMap_fiberIncl_eulerMap H) κ'
      hκ' hκr' ((eulerSection J).homotopyGroupMap m s) (fun x => ⟨fun hx => ?_, ?_⟩) fun a => ?_
    · obtain ⟨a, ha⟩ := exists_homotopyGroupMap_fiberIncl_eq (eulerMap J) m
        (x * ((eulerSection J).homotopyGroupMap m s)⁻¹)
        (by rw [map_mul, map_inv, homotopyGroupMap_fiberProj_eulerSection,
          show (fiberProj (eulerMap J)).homotopyGroupMap m x = s from hx, mul_inv_cancel])
      exact ⟨a, eq_mul_inv_iff_mul_eq.1 ha⟩
    · rintro ⟨a, rfl⟩
      show (fiberProj (eulerMap J)).homotopyGroupMap m _ = s
      rw [map_mul, homotopyGroupMap_fiberIncl_comp, one_mul,
        homotopyGroupMap_fiberProj_eulerSection]
    · show (fiberIncl (eulerMap J)).homotopyGroupMap m (J.loopUnit.homotopyGroupMap m s)⁻¹ *
          (eulerFiberAct J).homotopyGroupMap m ((fiberIncl (eulerMap J)).homotopyGroupMap m a *
            (eulerSection J).homotopyGroupMap m s) =
        (fiberIncl (eulerMap J)).homotopyGroupMap m a⁻¹ * (eulerSection J).homotopyGroupMap m s
      rw [map_mul, homotopyGroupMap_eulerFiberAct_fiberIncl,
        homotopyGroupMap_eulerFiberAct_eulerSection H, map_inv, mul_left_comm,
        inv_mul_cancel_left]
  exact key

/-- Values of Type P of a map that is not zero, and values of the same map that do not have
Type P: for a spectrum `J` with `π_m J ≅ ℤ(1)` and the trivial involution, the value of the
Euler class `J → J ∧ S^σ`, `x ↦ [x, 1/2]`, of the sign representation on a class `s` of `π_m J`
has Type P if and only if `s` is a square. -/
theorem hasTypePAt_eulerSign_iff (J : SequentialSpectrum.{0}) (m : ℤ)
    (hJ : ∃ κ : J.homotopyGroup m →* Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    (s : J.homotopyGroup m) :
    (eulerSign ((trivial ℤˣ).obj J)).HasTypePAt m s ↔ ∃ b : J.homotopyGroup m, b * b = s := by
  have h := isTypePTorsor_eulerSign_translate J m hJ
  constructor
  · intro hP
    by_contra hs
    refine (Complex.IsTypePTorsor.not_and_exists_neg_of_translate _ ?_ (h s)).1 hP
    rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := (J.weakEquivalences_loopUnit m).2 b
    have hc : J.loopUnit.homotopyGroupMap m (c * c) = J.loopUnit.homotopyGroupMap m s⁻¹ := by
      rw [map_mul, map_inv]
      exact hb
    exact hs ⟨c⁻¹, by rw [← mul_inv_rev, (J.weakEquivalences_loopUnit m).1 hc, inv_inv]⟩
  · rintro ⟨b, rfl⟩
    have h' : Complex.IsTypePTorsor ((fiberIncl (eulerMap J)).homotopyGroupMap m)
        (fun x => (fiberIncl (eulerMap J)).homotopyGroupMap m
            ((J.loopUnit.homotopyGroupMap m b)⁻¹ * (J.loopUnit.homotopyGroupMap m b)⁻¹) *
          (eulerFiberAct J).homotopyGroupMap m x)
        {x | (fiberProj (eulerMap J)).homotopyGroupMap m x = b * b} := by
      rw [← mul_inv, ← map_mul]
      exact h (b * b)
    exact (Complex.IsTypePTorsor.translate_mul_self_iff _).1 h'

/-- The sphere spectrum with the trivial involution, `π_0 S = ℤ` generated by the fundamental
class: the value of the Euler class `S → S ∧ S^σ` of the sign representation on the `k`-th
multiple of the fundamental class has Type P if and only if `k` is even; on the odd multiples
it is a torsor with involution of Type N. -/
theorem hasTypePAt_eulerSign_sphereUnit_zpow_iff (k : ℤ) :
    (eulerSign ((trivial ℤˣ).obj sphereSpectrum.{0})).HasTypePAt 0 (sphereUnit ^ k) ↔ Even k := by
  rw [hasTypePAt_eulerSign_iff _ 0 exists_injective_range_eq_sphereSpectrum]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨j, rfl⟩ := exists_zpow_sphereUnit b
    rw [← zpow_add] at hb
    exact ⟨j, (injective_zpow_sphereUnit hb).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨sphereUnit ^ j, (zpow_add _ _ _).symm⟩

end GSpectrum
