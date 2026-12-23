import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The points of the spectrum of an infinite product of copies of `𝔽₂`

The inclusions `Spec R_𝔭 ⟶ Spec R` of the points of `R = ∏_ℕ 𝔽₂` are flat closed immersions that
cover `Spec R`, and functions do not glue along them.

* `PointsOfBooleanProduct.incl`: the inclusions of the points.
* `PointsOfBooleanProduct.mem_range_incl`: they are jointly surjective.
* `PointsOfBooleanProduct.map_germ`, `PointsOfBooleanProduct.germ_eq`: the functions
  `germ`, which are `0` at the principal points and `1` at the others, agree on the overlaps.
* `PointsOfBooleanProduct.not_forall_appTop_eq_germ`: no function on `Spec R` restricts to them.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace PointsOfBooleanProduct

/-- The ring `∏_ℕ 𝔽₂`. -/
abbrev Ring : Type := ℕ → ZMod 2

/-- The points of `Spec (∏_ℕ 𝔽₂)`. -/
abbrev Point : Type := PrimeSpectrum Ring

/-- The scheme `Spec (∏_ℕ 𝔽₂)`. -/
abbrev space : Scheme.{0} := Spec (.of Ring)

/-- The local ring of a point. -/
abbrev Local (i : Point) : Type := Localization.AtPrime i.asIdeal

/-- The inclusion of a point. -/
abbrev incl (i : Point) : Spec (.of (Local i)) ⟶ space :=
  Spec.map (CommRingCat.ofHom (algebraMap Ring (Local i)))

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Every element of the ring is idempotent. -/
theorem mul_self (x : Ring) : x * x = x := by
  funext n
  simp only [Pi.mul_apply]
  generalize x n = a
  revert a
  decide

/-- The local rings are quotients. -/
theorem algebraMap_surjective (i : Point) : Function.Surjective (algebraMap Ring (Local i)) := by
  intro y
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq i.asIdeal.primeCompl y
  refine ⟨r, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  have h : algebraMap Ring (Local i) s = 1 := by
    apply (IsLocalization.map_units (Local i) s).mul_left_cancel
    rw [← map_mul, mul_self, mul_one]
  rw [h, mul_one]

instance (i : Point) : IsClosedImmersion (incl i) :=
  IsClosedImmersion.spec_of_surjective _ (algebraMap_surjective i)

instance (i : Point) : Flat (incl i) := by
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat Ring (Local i)))

/-- A point lies in the closure of no other. -/
theorem eq_of_le (p q : Point) (h : q.asIdeal ≤ p.asIdeal) : q = p := by
  refine PrimeSpectrum.ext (le_antisymm h fun r hr => ?_)
  have hq : r * (1 - r) ∈ q.asIdeal := by
    rw [mul_sub, mul_self, mul_one, sub_self]
    exact zero_mem _
  refine (q.isPrime.mem_or_mem hq).resolve_right fun h' => p.isPrime.ne_top ?_
  rw [Ideal.eq_top_iff_one]
  simpa using add_mem (h h') hr

/-- The inclusion of a point has no other value. -/
theorem incl_apply (i : Point) (y : Spec (.of (Local i))) : incl i y = i := by
  refine eq_of_le i _ fun r hr => by_contra fun hr' => y.isPrime.ne_top ?_
  exact Ideal.eq_top_of_isUnit_mem _ hr
    (IsLocalization.map_units (Local i) ⟨r, show r ∈ i.asIdeal.primeCompl from hr'⟩)

/-- The inclusions of the points are jointly surjective. -/
theorem mem_range_incl (x : space) : ∃ i, x ∈ Set.range (incl i) :=
  ⟨x, ⟨IsLocalRing.closedPoint (Local x), incl_apply x _⟩⟩

/-- The ideal of the functions that vanish at `n`. -/
def vanishing (n : ℕ) : Ideal Ring := RingHom.ker (Pi.evalRingHom (fun _ => ZMod 2) n)

open Classical in
/-- The function `0` at the principal points and `1` at the others. -/
def germ (i : Point) (A : Type) [CommRing A] : A := if ∃ n, i.asIdeal = vanishing n then 0 else 1

/-- Ring homomorphisms carry the functions `germ` to each other. -/
theorem map_germ (i : Point) {A B : CommRingCat.{0}} (f : A ⟶ B) : f.hom (germ i A) = germ i B := by
  unfold germ
  split_ifs <;> simp

/-- The functions `germ` agree wherever two points are compared. -/
theorem germ_eq {Z : Scheme.{0}} (i j : Point) (a : Z ⟶ Spec (.of (Local i)))
    (b : Z ⟶ Spec (.of (Local j))) (h : a ≫ incl i = b ≫ incl j) :
    germ i Γ(Z, ⊤) = germ j Γ(Z, ⊤) := by
  by_cases hij : i = j
  · rw [hij]
  · have : IsEmpty Z := ⟨fun z => hij (by
      rw [← incl_apply i (a z), ← incl_apply j (b z), ← Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply, h])⟩
    exact Subsingleton.elim _ _

/-- No element of `∏_ℕ 𝔽₂` is `0` at the principal points and `1` at the others: it would be `0`,
and there are points that are not principal. -/
theorem not_forall_algebraMap_eq_germ (a : Ring) :
    ¬ ∀ i, algebraMap Ring (Local i) a = germ i (Local i) := by
  intro h
  have ha : a = 0 := by
    funext n
    have hp : (vanishing n).IsPrime := RingHom.ker_isPrime _
    have := h ⟨vanishing n, hp⟩
    rw [germ, if_pos ⟨n, rfl⟩, IsLocalization.map_eq_zero_iff (vanishing n).primeCompl] at this
    obtain ⟨s, hs⟩ := this
    have h2 : s.1 n * a n = 0 := congrFun hs n
    exact (mul_eq_zero.1 h2).resolve_left s.2
  let J : Ideal Ring := Ideal.span (Set.range fun n => Pi.single n 1)
  have hJ : J ≠ ⊤ := by
    intro h1
    have h2 : J ≤ { carrier := {f : Ring | (Function.support f).Finite}
                    add_mem' := fun ha hb => (ha.union hb).subset (Function.support_add _ _)
                    zero_mem' := by simp
                    smul_mem' := fun c f hf =>
                      hf.subset (Function.support_mul_subset_right _ _) } := by
      rw [Ideal.span_le]
      rintro _ ⟨n, rfl⟩
      refine (Set.finite_singleton n).subset fun m hm => ?_
      by_contra hh
      exact hm (Pi.single_eq_of_ne hh _)
    have h3 : (Function.support (1 : Ring)).Finite := h2 (h1 ▸ Submodule.mem_top : (1 : Ring) ∈ J)
    rw [show Function.support (1 : Ring) = Set.univ by ext; simp] at h3
    exact Set.infinite_univ h3
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  have := h ⟨m, hm.isPrime⟩
  rw [ha, map_zero, germ, if_neg] at this
  · exact zero_ne_one this
  · rintro ⟨n, hn⟩
    have h4 : (Pi.single n 1 : Ring) ∈ vanishing n := by
      have := hJm (Ideal.subset_span ⟨n, rfl⟩)
      rw [← hn]
      exact this
    have h5 : (Pi.single n 1 : Ring) n = 0 := h4
    simp at h5

/-- No function on `Spec (∏_ℕ 𝔽₂)` restricts to the functions `germ` at the points. -/
theorem not_forall_appTop_eq_germ (t : Γ(space, ⊤)) :
    ¬ ∀ i, (incl i).appTop t = germ i Γ(Spec (.of (Local i)), ⊤) := by
  refine fun h => not_forall_algebraMap_eq_germ ((Scheme.ΓSpecIso (.of Ring)).hom t) fun i => ?_
  have := congrArg (fun f => f.hom t)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap Ring (Local i))))
  refine Eq.trans this.symm ?_
  change (Scheme.ΓSpecIso (.of (Local i))).hom.hom ((incl i).appTop.hom t) = _
  rw [show (incl i).appTop.hom t = _ from h i]
  exact map_germ i _

end PointsOfBooleanProduct
