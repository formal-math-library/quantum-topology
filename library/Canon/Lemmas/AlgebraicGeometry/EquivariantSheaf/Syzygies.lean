/-
Homogeneous syzygies on diagrams of graded rings.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram.Modules
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Homogeneous syzygies

Over a Noetherian chart with flat restrictions, finitely many homogeneous solutions of a system of
homogeneous linear equations generate the homogeneous solutions on every smaller chart.  This is
what keeps kernels of maps of coherent sheaves coherent.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.exists_syzygies`
-/

open CategoryTheory LaurentPolynomial LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The Noetherian charts with flat restrictions, as for a cover of a variety by affine charts. -/
class IsNoetherianFlat (X : GradedRingDiagram P) : Prop where
  isNoetherianRing : ∀ U, IsNoetherianRing (X.ring U)
  flat : ∀ {U V : P} (h : U ≤ V), (X.res h).toRingHom.Flat

namespace Site

theorem sum_coe {A B : X.Site} {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (homSubmodule A B).subtype f s

theorem zero_coe (A B : X.Site) : ((0 : A ⟶ B)).1 = 0 :=
  rfl

theorem comp_coe_eq {A B D : X.Site} (f : A ⟶ B) (g : B ⟶ D) (h : B.pos ≤ D.pos) :
    (f ≫ g).1 = X.res h f.1 * g.1 :=
  compVal_eq f.2.2 _ h

/-- The morphism out of `(U, w)` given by a function of the right weight. -/
def homMk {U : P} {w : ℤ} {A : X.Site} (hA : U ≤ A.pos) {a : X.ring A.pos}
    (ha : a ∈ X.piece A.pos (A.wt - w)) : (⟨U, w⟩ : X.Site) ⟶ A :=
  ⟨a, ha, fun h => absurd hA h⟩

end Site

/-- The component of weight `d` of a multiple by a function of weight `i`. -/
theorem coeff_coaction_mul {U : P} {a : X.ring U} {i : ℤ} (ha : a ∈ X.piece U i) (r : X.ring U)
    (d : ℤ) : (X.coaction U (a * r)).coeff d = a * (X.coaction U r).coeff (d - i) := by
  rw [map_mul, (mem_piece _).1 ha, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (d - i) fun m _ => by omega

/-- Finitely many homogeneous solutions generate, on every smaller chart, the homogeneous
solutions of a system of homogeneous equations. -/
theorem exists_syzygies [hX : IsNoetherianFlat X] {U : P} {κ μ : Type} [Fintype κ] [Fintype μ]
    (z : κ → ℤ) (u : μ → ℤ) (E : ∀ l k, (⟨U, u l⟩ : X.Site) ⟶ ⟨U, z k⟩) :
    ∃ (p : ℕ) (s : Fin p → ℤ) (σ : ∀ q k, (⟨U, z k⟩ : X.Site) ⟶ ⟨U, s q⟩),
      (∀ q l, ∑ k, E l k ≫ σ q k = 0) ∧
        ∀ A : X.Site, U ≤ A.pos → ∀ F : ∀ k, (⟨U, z k⟩ : X.Site) ⟶ A,
          (∀ l, ∑ k, E l k ≫ F k = 0) →
            ∃ g : ∀ q, (⟨U, s q⟩ : X.Site) ⟶ A, ∀ k, F k = ∑ q, σ q k ≫ g q := by
  classical
  have := hX.isNoetherianRing U
  let R := X.ring U
  let L : (κ → R) →ₗ[R] (μ → R) :=
    LinearMap.pi fun l => ∑ k, (E l k).1 • LinearMap.proj k
  have hL (v : κ → R) (l : μ) : L v l = ∑ k, (E l k).1 * v k := by
    simp [L, LinearMap.sum_apply]
  let H : Set (κ → R) := {v | L v = 0 ∧ ∃ t, ∀ k, v k ∈ X.piece U (t - z k)}
  -- every solution is a sum of homogeneous ones
  have hspan : ∀ v, L v = 0 → v ∈ Submodule.span R H := by
    intro v hv
    let comp (t : ℤ) : κ → R := fun k => (X.coaction U (v k)).coeff (t - z k)
    have hcomp (t : ℤ) : comp t ∈ H := by
      refine ⟨funext fun l => ?_, t, fun k => coeff_mem_piece (X.isCoaction U) _ _⟩
      have h0 : (X.coaction U (L v l)).coeff (t - u l) = 0 := by simp [hv]
      rw [hL, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h0
      rw [hL, Pi.zero_apply, ← h0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_coaction_mul (E l k).2.1]
      show (E l k).1 * (X.coaction U (v k)).coeff (t - z k) = _
      congr 2
      simp
    let T : Finset ℤ := Finset.univ.biUnion fun k =>
      (X.coaction U (v k)).coeff.support.image (· + z k)
    have hsum : v = ∑ t ∈ T, comp t := by
      funext k
      rw [Finset.sum_apply]
      have h1 : eval₂ (RingHom.id R) 1 (X.coaction U (v k)) = v k := (X.isCoaction U).1 (v k)
      have h2 : eval₂ (RingHom.id R) 1 (X.coaction U (v k)) =
          ∑ d ∈ (X.coaction U (v k)).coeff.support, (X.coaction U (v k)).coeff d := by
        conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (X.coaction U (v k))]
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [single_eq_C_mul_T, eval₂_C_mul_T, one_zpow, Units.val_one, mul_one]
        rfl
      have h3 : ∑ t ∈ T, comp t k =
          ∑ t ∈ (X.coaction U (v k)).coeff.support.image (· + z k), comp t k := by
        refine (Finset.sum_subset (Finset.subset_biUnion_of_mem
          (fun k => (X.coaction U (v k)).coeff.support.image (· + z k))
          (Finset.mem_univ k)) fun t _ ht => ?_).symm
        by_contra hne
        exact ht (Finset.mem_image.2 ⟨t - z k, Finsupp.mem_support_iff.2 hne, by ring⟩)
      rw [h3, Finset.sum_image fun a _ b _ h => add_right_cancel h]
      simp only [comp, add_sub_cancel_right]
      exact (h1.symm.trans h2)
    rw [hsum]
    exact sum_mem fun t _ => Submodule.subset_span (hcomp t)
  obtain ⟨S, hS, hSspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset H).1 (IsNoetherian.noetherian (Submodule.span R H))
  let e := S.equivFin
  let σv (q : Fin S.card) : κ → R := (e.symm q).1
  have hσH (q : Fin S.card) : σv q ∈ H := hS (e.symm q).2
  choose s hs using fun q => (hσH q).2
  let σ (q : Fin S.card) (k : κ) : (⟨U, z k⟩ : X.Site) ⟶ ⟨U, s q⟩ :=
    Site.homMk le_rfl (a := σv q k) (hs q k)
  refine ⟨S.card, s, σ, fun q l => Subtype.ext ?_, fun A hA F hF => ?_⟩
  · rw [Site.sum_coe, Site.zero_coe]
    refine Eq.trans ?_ ((hL (σv q) l).symm.trans (congrFun (hσH q).1 l))
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (Site.comp_coe_eq (E l k) (σ q k) le_rfl).trans ?_
    rw [X.res_self]
    rfl
  let φ := X.res hA
  let : Algebra R (X.ring A.pos) := φ.toRingHom.toAlgebra
  have : Module.Flat R (X.ring A.pos) := hX.flat hA
  let x : (κ → R) →ₗ[R] X.ring A.pos :=
    ∑ k, (LinearMap.proj k).smulRight (F k).1
  have hx (v : κ → R) : x v = ∑ k, φ (v k) * (F k).1 := by
    simp [x, LinearMap.sum_apply]
    rfl
  let row (l : μ) : κ → R := fun k => (E l k).1
  let f : (μ → R) →ₗ[R] (κ → R) := ∑ l, (LinearMap.proj l).smulRight (row l)
  have hxf : x ∘ₗ f = 0 := by
    refine LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_
    have hl : f (Pi.single l 1) = row l := by
      rw [LinearMap.sum_apply, Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
      simp
    simp only [LinearMap.comp_apply, LinearMap.coe_single, hl, hx, LinearMap.zero_apply, row]
    have h := congrArg Subtype.val (hF l)
    rw [Site.sum_coe, Site.zero_coe] at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
    exact (Site.comp_coe_eq (E l k) (F k) hA).symm
  obtain ⟨n, a, y, hxy, haf⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hxf
  let b (j : Fin n) : κ → R := fun k => a (Pi.single k 1) j
  have hb (j : Fin n) : L (b j) = 0 := by
    funext l
    have h := DFunLike.congr_fun (LinearMap.congr_fun haf (Pi.single l 1)) j
    have hl : f (Pi.single l 1) = row l := by
      rw [LinearMap.sum_apply, Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
      simp
    rw [LinearMap.comp_apply, hl, pi_eq_sum_univ' (row l), map_sum] at h
    rw [hL]
    simpa [row, b, Finsupp.finsetSum_apply] using h
  have hmem (j : Fin n) : ∃ c : Fin S.card → R, ∑ q, c q • σv q = b j := by
    refine (Submodule.mem_span_range_iff_exists_fun R).1 ?_
    have hr : Set.range σv = (S : Set (κ → R)) := by
      ext v
      constructor
      · rintro ⟨q, rfl⟩
        exact (e.symm q).2
      · intro hv
        exact ⟨e ⟨v, hv⟩, by simp [σv]⟩
    rw [hr, ← hSspan]
    exact hspan _ (hb j)
  choose c hc using hmem
  let g' (q : Fin S.card) : X.ring A.pos := ∑ j, φ (c j q) * y (Finsupp.single j 1)
  have hF' (k : κ) : (F k).1 = ∑ q, φ (σv q k) * g' q := by
    have h1 : x (Pi.single k 1) = (F k).1 := by
      rw [hx, Finset.sum_eq_single k (fun m _ hm => by simp [hm]) (by simp)]
      simp
    have h2 : a (Pi.single k 1) = ∑ j, b j k • Finsupp.single j 1 := by
      simp [b, Finsupp.univ_sum_single]
    rw [← h1, hxy, LinearMap.comp_apply, h2, map_sum]
    simp only [map_smul, Algebra.smul_def, g', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc j, Finset.sum_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    show φ (c j q * σv q k) * _ = _
    rw [map_mul]
    ring
  refine ⟨fun q => Site.homMk hA
    (coeff_mem_piece (X.isCoaction A.pos) (g' q) (A.wt - s q)), fun k => Subtype.ext ?_⟩
  rw [Site.sum_coe]
  have h1 : (X.coaction A.pos (F k).1).coeff (A.wt - z k) = (F k).1 := by
    rw [(mem_piece _).1 (F k).2.1, coeff_C_mul_T, if_pos rfl]
  rw [← h1, hF' k, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_coaction_mul (res_mem_piece hA (hs q k))]
  refine Eq.trans ?_ (Site.comp_coe_eq (σ q k) _ hA).symm
  show _ * (X.coaction A.pos (g' q)).coeff _ = _ * (X.coaction A.pos (g' q)).coeff _
  rw [show A.wt - z k - (s q - z k) = A.wt - s q by ring]
  rfl

end AlgebraicGeometry.GradedRingDiagram
