/-
The sections of the large powers of an ample line bundle separate points.
-/
import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Sections
import Canon.Lemmas.Checks.AmpleSections.LargePowers
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# The sections of an ample line bundle separate points

Over an algebraically closed field the sections of every large power of an ample line bundle
separate the closed points.

## Main results

* `Checks.AmpleSections.exists_finset_sub_mem`: finitely many functions separate the points of an
  affine variety.
* `Checks.AmpleSections.eventually_forall_exists_notMem`: the sections separate the closed points.
-/

universe u

open CategoryTheory Opposite TopologicalSpace Filter AlgebraicGeometry Scheme.Modules
open StatementNotions

namespace Checks.AmpleSections

/-- Let `A` be a finitely generated algebra over an algebraically closed field. Finitely many
elements of `A` are such that each maximal ideal is told apart from every other prime ideal by the
difference of one of them and a constant. -/
theorem exists_finset_sub_mem {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] {φ : k →+* A}
    (hφ : φ.FiniteType) : ∃ G : Finset A, ∀ m p : Ideal A, m.IsMaximal → p ≠ ⊤ → m ≠ p →
      ∃ g ∈ G, ∃ c : k, g - φ c ∈ m ∧ g - φ c ∉ p := by
  let := φ.toAlgebra
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := k) (A := A) (self := hφ)
  refine ⟨G, fun m p hm hp hmp => ?_⟩
  by_contra! h
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) :=
    (show Algebra.FiniteType k A from hφ).of_surjective (Ideal.Quotient.mkₐ k m)
      Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)
  have key (a : A) : ∃ c : k, a - φ c ∈ m ∧ a - φ c ∈ p := by
    refine Algebra.adjoin_induction (R := k) (s := (G : Set A))
      (p := fun a _ => ∃ c : k, a - φ c ∈ m ∧ a - φ c ∈ p) (fun g hg => ?_) (fun r => ⟨r, ?_⟩)
      (fun a b _ _ ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, ?_⟩) (fun a b _ _ ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c * d, ?_⟩)
      (hG ▸ Algebra.mem_top)
    · obtain ⟨c, hc⟩ := hbij.2 (Ideal.Quotient.mk m g)
      have hgc : g - φ c ∈ m := Ideal.Quotient.eq.1 hc.symm
      exact ⟨c, hgc, h g hg c hgc⟩
    · rw [show algebraMap k A r - φ r = 0 from sub_self _]
      exact ⟨m.zero_mem, p.zero_mem⟩
    · rw [map_add, add_sub_add_comm]
      exact ⟨m.add_mem hc.1 hd.1, p.add_mem hc.2 hd.2⟩
    · rw [map_mul, show a * b - φ c * φ d = (a - φ c) * b + φ c * (b - φ d) by ring]
      exact ⟨m.add_mem (m.mul_mem_right _ hc.1) (m.mul_mem_left _ hd.1),
        p.add_mem (p.mul_mem_right _ hc.2) (p.mul_mem_left _ hd.2)⟩
  refine hmp (hm.eq_of_le hp fun a ha => ?_)
  obtain ⟨c, hc, hc'⟩ := key a
  have hcm : φ c ∈ m := by simpa using m.sub_mem ha hc
  have hc0 : c = 0 := by
    by_contra hne
    exact hm.ne_top (m.eq_top_of_isUnit_mem hcm ((IsUnit.mk0 c hne).map φ))
  simpa [hc0] using hc'

variable {X : Scheme.{u}} {L : X.Modules} {k : Type u} [Field k] [IsAlgClosed k]

/-- Finitely many functions on an affine open set separate its closed points from the other points,
up to constants. -/
theorem exists_finset_basicOpen (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {U : X.Opens}
    (hU : IsAffineOpen U) : ∃ G : Finset Γ(X, U), ∀ x ∈ U, ∀ y ∈ U, IsClosed {x} → x ≠ y →
      ∃ g ∈ G, ∃ c : Γ(X, ⊤), x ∉ X.basicOpen (g - X.presheaf.map (homOfLE le_top).op c) ∧
        y ∈ X.basicOpen (g - X.presheaf.map (homOfLE le_top).op c) := by
  let φ : k →+* Γ(X, U) :=
    (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  obtain ⟨G, hG⟩ := exists_finset_sub_mem hφ
  refine ⟨G, fun x hx y hy hcl hxy => ?_⟩
  have hne : (hU.primeIdealOf ⟨x, hx⟩).asIdeal ≠ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := fun h =>
    hxy <| (hU.fromSpec_primeIdealOf ⟨x, hx⟩).symm.trans
      ((congrArg hU.fromSpec (PrimeSpectrum.ext h)).trans (hU.fromSpec_primeIdealOf ⟨y, hy⟩))
  obtain ⟨g, hg, c, hc, hc'⟩ := hG _ _ (hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hcl)
    (hU.primeIdealOf ⟨y, hy⟩).2.ne_top hne
  refine ⟨g, hg, f.appTop ((Scheme.ΓSpecIso (.of k)).inv c), ?_, ?_⟩
  · rw [Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hx⟩, not_not]
    exact hc
  · exact (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨y, hy⟩ _).2 hc'

/-- If a section times powers of `s` extends, so does its difference with a global section. -/
theorem exists_res_eq_sub {M N : X.Modules} {s : Γ(N, ⊤)} {K l : ℕ} {U : X.Opens} {e : Γ(M, U)}
    {t : Γ(tensorObj (tensorObj M (tensorPower N K)) (tensorPower N l), ⊤)}
    (ht : (tensorObj (tensorObj M (tensorPower N K)) (tensorPower N l)).res le_top t =
      tmul (tmul e (powSection (N.res le_top s) K)) (powSection (N.res le_top s) l))
    (q : Γ(M, ⊤)) : ∃ t' : Γ(tensorObj (tensorObj M (tensorPower N K)) (tensorPower N l), ⊤),
      (tensorObj (tensorObj M (tensorPower N K)) (tensorPower N l)).res le_top t' =
        tmul (tmul (e - M.res le_top q) (powSection (N.res le_top s) K))
          (powSection (N.res le_top s) l) := by
  refine ⟨t - tmul (tmul q (powSection s K)) (powSection s l), (map_sub _ _ _).trans ?_⟩
  rw [sub_tmul, sub_tmul, ← ht]
  refine congrArg (_ - ·) ((res_tmul_powSection _ _ _ _).trans ?_)
  rw [res_tmul_powSection]

/-- Some power of an ample line bundle has sections that separate the closed points from all other
points. -/
theorem exists_forall_exists_notMem [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hL : IsAmple L) : ∃ n, ∀ x y : X, IsClosed {x} → x ≠ y →
      ∃ t : Γ(tensorPower L n, ⊤), x ∉ nonvanishingLocus _ t ∧ y ∈ nonvanishingLocus _ t := by
  obtain ⟨m, hm, hcov⟩ := exists_forall_isAffineOpen hL
  obtain ⟨hinv, hX, -⟩ := hL
  have hN := isInvertible_tensorPower hinv m
  choose s hxs hs using hcov
  obtain ⟨c, hc⟩ := CompactSpace.elim_nhds_subcover
    (fun x => (nonvanishingLocus _ (s x) : Set X))
    fun x => (nonvanishingLocus _ (s x)).2.mem_nhds (hxs x)
  choose G hG using fun x => exists_finset_basicOpen f (hs x)
  have key : ∀ᶠ K in atTop, ∀ i : c, ∀ g : G i.1, ∀ᶠ l in atTop,
      ∃ t, Scheme.Modules.res _ le_top t =
        tmul (tmul (M := tensorPower L 0) g.1 (powSection (Scheme.Modules.res _ le_top (s i.1)) K))
          (powSection (Scheme.Modules.res _ le_top (s i.1)) l) :=
    eventually_all.2 fun i => eventually_all.2 fun g =>
      eventually_exists_res_eq (isInvertible_tensorPower hinv 0) hN (s i.1) g.1
  obtain ⟨K, hK, hK1⟩ := (key.and (eventually_ge_atTop 1)).exists
  obtain ⟨l, hl⟩ := (eventually_all.2 fun i => eventually_all.2 (hK i)).exists
  obtain ⟨φ⟩ := nonempty_iso_tensorPower hinv 0 m K l
  rw [zero_add] at φ
  refine ⟨m * (K + l), fun x y hx hxy => ?_⟩
  obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.1 (hc.ge (Set.mem_univ y))
  by_cases hxi : x ∈ nonvanishingLocus _ (s i)
  · obtain ⟨g, hg, a, hax, hay⟩ := hG i x hxi y hy hx hxy
    obtain ⟨t, ht⟩ := hl ⟨i, hi⟩ ⟨g, hg⟩
    obtain ⟨t', ht'⟩ := exists_res_eq_sub (M := tensorPower L 0) ht a
    have hmem {z : X} (hz : z ∈ nonvanishingLocus _ (s i)) :=
      mem_nonvanishingLocus_of_res_eq hN ht' le_rfl (isGenerator_one _)
        (h := g - X.presheaf.map (homOfLE le_top).op a)
        ((res_self _).trans (mul_one (M := Γ(X, nonvanishingLocus _ (s i))) _).symm) hz hz
    refine ⟨φ.hom.app ⊤ t', ?_⟩
    rw [nonvanishingLocus_map_iso]
    exact ⟨fun h => hax ((hmem hxi).1 h), (hmem hy).2 hay⟩
  · obtain ⟨u, -, hu⟩ := exists_le_nonvanishingLocus hinv (s i) (K + l)
    rw [← hu (by omega)] at hxi
    exact ⟨u, hxi, (hu (by omega)).ge hy⟩

/-- **The sections of every large power of an ample line bundle separate the closed points** from
all other points. -/
theorem eventually_forall_exists_notMem [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hL : IsAmple L) : ∀ᶠ n in atTop, ∀ x y : X, IsClosed {x} → x ≠ y →
      ∃ t : Γ(tensorPower L n, ⊤), x ∉ nonvanishingLocus _ t ∧ y ∈ nonvanishingLocus _ t := by
  obtain ⟨m, hm⟩ := exists_forall_exists_notMem f hL
  filter_upwards [eventually_ge_atTop m,
    (tendsto_sub_atTop_nat m).eventually (eventually_forall_exists_mem hL)] with n hn h x y hx hxy
  obtain ⟨t, hxt, hyt⟩ := hm x y hx hxy
  obtain ⟨u, hu⟩ := h y
  obtain ⟨v, hv⟩ := exists_nonvanishingLocus_eq_inf hL.1 (Nat.add_sub_cancel' hn) t u
  exact ⟨v, fun h => hxt (hv.le h).1, hv.ge ⟨hyt, hu⟩⟩

end Checks.AmpleSections
