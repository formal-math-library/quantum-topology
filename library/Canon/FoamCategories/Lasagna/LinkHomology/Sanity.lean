/-
Tests for the bigraded homology of drawn diagrams and its maps.
-/
import Canon.FoamCategories.Lasagna.LinkHomology
import Canon.Lemmas.FoamCategories.CrossinglessChains
import Canon.Lemmas.FoamCategories.Lasagna.CircleHomology
import Canon.Lemmas.FoamCategories.Lasagna.CupMap
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSpan
import Canon.Lemmas.FoamCategories.Lasagna.SaddleMap
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces
import Canon.Lemmas.FoamCategories.Reidemeister.StandardCurlMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading
import Canon.LinkPoly.FoamEvaluation.Homology.Sanity
import Canon.Lemmas.FoamCategories.Lasagna.EulerCharacteristic
import Canon.Lemmas.FoamCategories.Lasagna.UnknotAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainDimensions

/-!
# Tests for the bigraded homology of drawn diagrams

* The parts span the homology and are the homologies of the bidegrees.
* The empty diagram has, over every ring, homology in the bidegree `(0, 0)` and in no other; over
  `ℚ` it is one line.
* For every `N` and over every nontrivial ring the unknot has homology in the `N` bidegrees
  `(0, 1 - N + 2 i)`, `i < N`, and in no other.
* Over every ring the unknot has the Frobenius algebra `k[X] / (X ^ N)`: discs with dots are the
  powers of `X`, a pair of pants multiplies and the cap takes the coefficient of `X ^ (N - 1)`.
* Over `ℚ` the graded Euler characteristic is the `gl_N` invariant of the blackboard framed link.
* For `gl_3` the unknot has over `ℚ` one line in each of the bidegrees `(0, 2)`, `(0, 0)`,
  `(0, -2)` and none in `(2, 0)`.
* For `gl_2` a positive curl has a line in the bidegree `(0, 1)`, as the unknot, and nothing in
  `(-1, 1)`, where it has chains: the differential is felt and `q` is independent of the framing.
* For `gl_2` the positive Hopf link has a line in `(-2, 6)` and one in `(0, 0)`: neither degree is
  turned round.
* Between different diagrams there are chain maps of the degrees of the source: a saddle of
  degree `N - 1`, a cup of degree `1 - N` injective on homology, and a first move of degree `0`
  from a strand to a curl of either sign that is onto in each bidegree.
* The class of a chain goes to the class of its image, without a sign.
* The identity is a chain map and induces the identity, composites induce composites, and a chain
  map of degree `d` carries the part `(i, j)` to `(i, j + d)`, so it raises the quantum degree of
  the summands by `d` less `N - 1` times the change of the writhe.
* Less `N - 1` times the writhe the power of `q` of a resolution is minus its homological degree:
  the crossing complexes with `q` at the thick positive and `q⁻¹` at the thick negative web.
  Over `ℤ` the summand at `(i, j)` is the homology in `(i, j)` of the complex of foams with that
  grading, nothing tensored; it is the part `(i, j + (N - 1) w)`.
* A positive curl has the summands of the unknot with `q` lowered by `N - 1`, for every `N ≥ 2`.
* Multiplication by an integer is a chain map inducing that multiple; multiplication by
  `x₁ + ⋯ + x_N` is a chain map of degree two, with no degree minus two, inducing zero.
* Maps that are inverse up to homotopy induce inverse isomorphisms; the zero maps between the
  empty diagram and a circle coloured above `N` are not inverse up to homotopy.
* Maps homotopic to zero are chain maps, whether their degree is odd or even, and induce zero.
* Graded chain maps are the morphisms between the cochain complexes of the diagrams that move the
  second grading, and two diagrams have graded chain maps inverse up to homotopy exactly when they
  are homotopy equivalent in the sense of `GlFoam.DrawnDiagram.GradedHomotopyEquivalent`.
-/

namespace FoamCat.LinkHomologyTest

open GlFoam CategoryTheory TensorProduct
open scoped DirectSum

set_option maxSynthPendingDepth 3

open GlFoam.DrawnDiagram GlFoam.Witness

section

variable (N : ℕ) (k : Type) [CommRing k] (D : DrawnDiagram)

/-- A part is the homology of its bidegree. -/
theorem nonempty_part_equiv (p : ℤ × ℤ) :
    Nonempty (KhR.part N k D p ≃ₗ[k] (D.specialHomology N ℤ k p.1 p.2 : Type)) :=
  ⟨(LinearEquiv.ofInjective _ (KhR.of_injective p.1 p.2)).symm⟩

/-- The homology is the direct sum of its parts. -/
theorem iSup_part : ⨆ p, KhR.part N k D p = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using KhR.induction_on with
  | zero => exact zero_mem _
  | of i j v => exact Submodule.mem_iSup_of_mem (i, j) ⟨v, rfl⟩
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- The summand of the homology at the bidegree `p`. -/
noncomputable def summand (p : ℤ × ℤ) : Submodule k (KhR N k D) :=
  LinearMap.range (DirectSum.lof k (ℤ × ℤ) _ p)

/-- The summand at `(i, j)` of a diagram of writhe `w` is the part `(i, j + (N - 1) w)`. -/
theorem summand_eq_part (i j : ℤ) : summand N k D (i, j) =
    KhR.part N k D (i, j + ((N : ℤ) - 1) * ∑ c, D.crossingSign c) :=
  (congrArg LinearMap.range (KhR.of_add_shift (N := N) (k := k) (D := D) i j)).symm

/-- Summands of one bidegree agree when they are written in the same degree. -/
theorem lof_mk_congr {i j j' : ℤ} (e : j = j')
    (y : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))))
    (y' : ↥(D.specialPart N ℤ k i j' ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))))
    (h : y.1 = y'.1) :
    KhR.of N k D i j (Submodule.Quotient.mk y) =
      KhR.of N k D i j' (Submodule.Quotient.mk y') := by
  subst e
  rw [Subtype.ext h]

end

section maps

variable {N : ℕ} {k : Type} [CommRing k] {D D' D'' : DrawnDiagram} {d : ℤ}

/-- The map of a chain map on a class. -/
theorem homologyMap_mk (f : GradedChainMap N D D' d) (i j : ℤ)
    (y : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1)))) :
    f.homologyMap k (KhR.of N k D i j (Submodule.Quotient.mk y)) =
      KhR.of N k D' i (j + d) (Submodule.Quotient.mk (f.cycleMap k i j y)) :=
  f.homologyMap_of i j _

/-- The class of a chain `1 ⊗ x` goes to the class of `1 ⊗ f x`, whatever the degree of `f`: no sign
comes in. -/
theorem homologyMap_one_tmul : ∀ (N : ℕ) (k : Type) [CommRing k] (D D' : DrawnDiagram) (d : ℤ)
    (f : GradedChainMap N D D' d) (i j : ℤ) (x : D.Chain N ℤ i)
    (y : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))))
    (y' : ↥(D'.specialPart N ℤ k i (j + d) ⊓
      LinearMap.ker (D'.specialDifferential N ℤ k i (i + 1)))),
    y.1 = 1 ⊗ₜ[ℤ] Submodule.Quotient.mk x →
    y'.1 = 1 ⊗ₜ[ℤ] Submodule.Quotient.mk (f.toFun i x) →
    f.homologyMap k (KhR.of N k D i j (Submodule.Quotient.mk y)) =
      KhR.of N k D' i (j + d) (Submodule.Quotient.mk y') := by
  intro N k _ D D' d f i j x y y' h h'
  refine (homologyMap_mk f i j y).trans (lof_mk_congr N k D' rfl _ y' ?_)
  exact (congrArg (f.specialMap k i) h).trans ((f.specialMap_tmul_mk k i 1 x).trans h'.symm)

/-- Two maps on the homology that agree on the classes of cycles are equal. -/
theorem ext_classes {M : Type} [AddCommGroup M] [Module k M] {f g : KhR N k D →ₗ[k] M}
    (h : ∀ (i j : ℤ)
      (y : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1)))),
      f (KhR.of N k D i j (Submodule.Quotient.mk y)) =
        g (KhR.of N k D i j (Submodule.Quotient.mk y))) : f = g := by
  refine KhR.hom_ext fun i j v => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact h i j y

/-- A chain map of degree `d` carries the bidegree `(i, j)` to `(i, j + d)`. -/
theorem homologyMap_mem_part (f : GradedChainMap N D D' d) (p : ℤ × ℤ) {x : KhR N k D}
    (hx : x ∈ KhR.part N k D p) : f.homologyMap k x ∈ KhR.part N k D' (p.1, p.2 + d) := by
  obtain ⟨v, rfl⟩ := hx
  exact ⟨f.bidegreeMap k p.1 p.2 v, (f.homologyMap_of p.1 p.2 v).symm⟩

/-- A chain map of degree `d` raises the quantum degree of the homology by `d` less `N - 1` times
the change of the writhe. -/
theorem homologyMap_mem_summand (f : GradedChainMap N D D' d) {i j : ℤ} {x : KhR N k D}
    (hx : x ∈ summand N k D (i, j)) : f.homologyMap k x ∈ summand N k D'
      (i, j + (d - ((N : ℤ) - 1) * (∑ c, D'.crossingSign c - ∑ c, D.crossingSign c))) := by
  rw [summand_eq_part] at hx ⊢
  convert homologyMap_mem_part f _ hx using 2
  exact Prod.ext rfl (by ring)

set_option maxHeartbeats 1000000 in
/-- The identity chain map induces the identity. -/
theorem homologyMap_id : ∀ (N : ℕ) (k : Type) [CommRing k] (D : DrawnDiagram)
    (f : GradedChainMap N D D 0), (∀ i, f.toFun i = LinearMap.id) →
    f.homologyMap k = LinearMap.id := fun N k _ D f hf => ext_classes fun i j y => by
  refine (homologyMap_mk f i j y).trans (lof_mk_congr N k D (add_zero j) _ y ?_)
  show f.specialMap k i y.1 = y.1
  generalize y.1 = x
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb]
  | tmul a b =>
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [GradedChainMap.specialMap_tmul_mk, hf]
    rfl

set_option maxHeartbeats 1000000 in
/-- A composite of chain maps induces the composite. -/
theorem homologyMap_comp {d' e : ℤ} (he : e = d + d') (f : GradedChainMap N D D' d)
    (g : GradedChainMap N D' D'' d') (h : GradedChainMap N D D'' e)
    (hh : ∀ i, h.toFun i = (g.toFun i).comp (f.toFun i)) :
    h.homologyMap k = (g.homologyMap k).comp (f.homologyMap k) := ext_classes fun i j y => by
  subst he
  rw [LinearMap.comp_apply, homologyMap_mk h i j y, homologyMap_mk f i j y, homologyMap_mk g]
  refine lof_mk_congr N k D'' (add_assoc j d d').symm _ _ ?_
  show h.specialMap k i y.1 = g.specialMap k i (f.specialMap k i y.1)
  generalize y.1 = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul a b =>
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk,
      GradedChainMap.specialMap_tmul_mk, hh]
    rfl

/-- A homotopy at `x₁ = … = x_N = 0` with coefficients in `k`. -/
noncomputable def specialHomotopy (h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i')
    (i i' : ℤ) : D.SpecialChain N ℤ k i →ₗ[k] D'.SpecialChain N ℤ k i' :=
  LinearMap.baseChange k ((Submodule.mapQ _ _ (h i i') <| Submodule.map_le_iff_le_comap.1 <| by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top).restrictScalars ℤ)

/-- It moves the quantum degree as the homotopy does. -/
theorem specialHomotopy_mem {h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i'}
    {i i' j j' : ℤ} (hh : ∀ x ∈ D.chainPart N ℤ i j, h i i' x ∈ D'.chainPart N ℤ i' j')
    {x : D.SpecialChain N ℤ k i} (hx : x ∈ D.specialPart N ℤ k i j) :
    specialHomotopy h i i' x ∈ D'.specialPart N ℤ k i' j' := by
  rw [DrawnDiagram.specialPart, Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
    exact Submodule.tmul_mem_baseChange_of_mem _ ⟨_, hh z hz, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha

set_option maxHeartbeats 1000000 in
/-- A composite homotopic to the identity induces the identity. -/
theorem homologyMap_comp_eq_id (f : GradedChainMap N D D' 0) (g : GradedChainMap N D' D 0)
    (h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i')
    (hdeg : ∀ i i' j, ∀ x ∈ D.chainPart N ℤ i j, h i i' x ∈ D.chainPart N ℤ i' j)
    (hh : ∀ i, (g.toFun i).comp (f.toFun i) - LinearMap.id =
      (D.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
        (h (i + 1) i).comp (D.differential N ℤ i (i + 1))) :
    (g.homologyMap k).comp (f.homologyMap k) = LinearMap.id := ext_classes fun i j y => by
  rw [LinearMap.comp_apply, homologyMap_mk f i j y, homologyMap_mk g, LinearMap.id_apply]
  refine (lof_mk_congr N k D (by omega : j + 0 + 0 = j) _
    ⟨(g.cycleMap k i (j + 0) (f.cycleMap k i j y)).1, ?_⟩ rfl).trans ?_
  · simpa using (g.cycleMap k i (j + 0) (f.cycleMap k i j y)).2
  refine congrArg _ ((Submodule.Quotient.eq _).2 ?_)
  have key : ∀ x, g.specialMap k i (f.specialMap k i x) - x =
      D.specialDifferential N ℤ k (i - 1) i (specialHomotopy h i (i - 1) x) +
        specialHomotopy h (i + 1) i (D.specialDifferential N ℤ k i (i + 1) x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [add_sub_add_comm, ha, hb, add_add_add_comm]
    | tmul a b =>
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk,
        ← TensorProduct.tmul_sub, ← Submodule.Quotient.mk_sub]
      have e := LinearMap.congr_fun (hh i) b
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.add_apply] at e
      rw [e, Submodule.Quotient.mk_add, TensorProduct.tmul_add]
      rfl
  refine ⟨specialHomotopy h i (i - 1) y.1, specialHomotopy_mem (hdeg i (i - 1) j) y.2.1, ?_⟩
  have hy : D.specialDifferential N ℤ k i (i + 1) y.1 = 0 := y.2.2
  refine Eq.symm (Eq.trans (key y.1) ?_)
  rw [hy, map_zero, add_zero]

set_option maxHeartbeats 1000000 in
/-- **Homotopic to zero.**  Whatever the degree `d` of maps `h` that lower the homological degree,
the differential after `h` plus `h` after the differential is a chain map of degree `d`, and it is
zero on homology. -/
theorem exists_nullHomotopic : ∀ (N : ℕ) (k : Type) [CommRing k] (D D' : DrawnDiagram) (d : ℤ)
    (h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i'),
    (∀ i i' j, ∀ x ∈ D.chainPart N ℤ i j, h i i' x ∈ D'.chainPart N ℤ i' (j + d)) →
    ∃ f : GradedChainMap N D D' d,
      (∀ i, f.toFun i = (D'.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
        (h (i + 1) i).comp (D.differential N ℤ i (i + 1))) ∧ f.homologyMap k = 0 := by
  intro N k _ D D' d h hdeg
  have comp : ∀ (D : DrawnDiagram) (a b c : ℤ), b = a + 1 → c = b + 1 →
      (D.differential N ℤ b c).comp (D.differential N ℤ a b) = 0 := by
    rintro D a _ _ rfl rfl
    exact D.differential_comp N ℤ a
  have keep : ∀ (D : DrawnDiagram) (a b j : ℤ), b = a + 1 → ∀ x ∈ D.chainPart N ℤ a j,
      D.differential N ℤ a b x ∈ D.chainPart N ℤ b j := by
    rintro D a _ j rfl x hx
    exact (D.isComplex N ℤ).2.1 a j ⟨x, hx, rfl⟩
  let f : GradedChainMap N D D' d :=
    { toFun i := (D'.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
        (h (i + 1) i).comp (D.differential N ℤ i (i + 1))
      comm i i' := by
        by_cases hi : i' = i + 1
        · subst hi
          have e : ∀ a, a = i → (D'.differential N ℤ a (i + 1)).comp (h (i + 1) a) =
              (D'.differential N ℤ i (i + 1)).comp (h (i + 1) i) := by
            rintro _ rfl
            rfl
          rw [LinearMap.comp_add, ← LinearMap.comp_assoc, comp D' (i - 1) i (i + 1) (by omega) rfl,
            LinearMap.zero_comp, zero_add, LinearMap.add_comp, e _ (by omega),
            LinearMap.comp_assoc, LinearMap.comp_assoc, comp D i (i + 1) (i + 1 + 1) rfl rfl,
            LinearMap.comp_zero, add_zero]
        · rw [D'.differential_eq_zero N ℤ hi, D.differential_eq_zero N ℤ hi, LinearMap.zero_comp,
            LinearMap.comp_zero]
      shifts i j x hx := add_mem
        (keep D' (i - 1) i (j + d) (by omega) _ (hdeg i (i - 1) j x hx))
        (hdeg (i + 1) i j _ (keep D i (i + 1) j rfl x hx)) }
  refine ⟨f, fun _ => rfl, ext_classes fun i j y => ?_⟩
  have key : ∀ x, f.specialMap k i x =
      D'.specialDifferential N ℤ k (i - 1) i (specialHomotopy h i (i - 1) x) +
        specialHomotopy h (i + 1) i (D.specialDifferential N ℤ k i (i + 1) x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb, add_add_add_comm]
    | tmul a b =>
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      have e : f.toFun i b = D'.differential N ℤ (i - 1) i (h i (i - 1) b) +
        h (i + 1) i (D.differential N ℤ i (i + 1) b) := rfl
      rw [GradedChainMap.specialMap_tmul_mk, e, Submodule.Quotient.mk_add, TensorProduct.tmul_add]
      rfl
  refine (homologyMap_mk f i j y).trans ((congrArg (KhR.of N k D' i (j + d))
    ((Submodule.Quotient.mk_eq_zero _).2 ?_)).trans (map_zero _))
  refine ⟨specialHomotopy h i (i - 1) y.1, specialHomotopy_mem (hdeg i (i - 1) j) y.2.1, ?_⟩
  have hy : D.specialDifferential N ℤ k i (i + 1) y.1 = 0 := y.2.2
  refine Eq.symm ((key y.1).trans ?_)
  rw [hy, map_zero, add_zero]

/-- Maps inverse up to homotopy induce inverse maps on homology. -/
theorem homologyMap_homotopyInverse : ∀ (N : ℕ) (k : Type) [CommRing k] (D D' : DrawnDiagram)
    (f : GradedChainMap N D D' 0) (g : GradedChainMap N D' D 0), f.IsHomotopyInverse g →
    (g.homologyMap k).comp (f.homologyMap k) = LinearMap.id ∧
      (f.homologyMap k).comp (g.homologyMap k) = LinearMap.id :=
  fun _ _ _ _ _ f g ⟨⟨h, _, hd, hh⟩, ⟨h', _, hd', hh'⟩⟩ =>
    ⟨homologyMap_comp_eq_id f g h hd hh, homologyMap_comp_eq_id g f h' hd' hh'⟩

/-- An isomorphism: the induced map of a homotopy equivalence is bijective. -/
theorem homologyMap_bijective (f : GradedChainMap N D D' 0) (g : GradedChainMap N D' D 0)
    (h : f.IsHomotopyInverse g) : Function.Bijective (f.homologyMap k) :=
  have h' := homologyMap_homotopyInverse N k D D' f g h
  Function.bijective_iff_has_inverse.2
    ⟨g.homologyMap k, fun x => LinearMap.congr_fun h'.1 x, fun x => LinearMap.congr_fun h'.2 x⟩

end maps

section examples

set_option synthInstance.maxHeartbeats 400000

variable {N : ℕ} {k : Type} [CommRing k] (D : DrawnDiagram)

/-- The power of `q` of a resolution less `N - 1` times the writhe is minus its homological degree,
so a thick positive web has `q`, a thick negative one `q⁻¹` and an oriented one `1`. -/
theorem stateShift_sub_writhe (hD : D.IsUncoloured) (r : D.State) :
    D.stateShift N r - ((N : ℤ) - 1) * ∑ c, D.crossingSign c = -D.stateDegree r := by
  unfold stateShift stateDegree
  rw [neg_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : D.baseShift N c = (N : ℤ) - 1 := by
    simp [baseShift, leftColour, rightColour, hD _]
  rw [h]
  ring

/-- Multiplication by a polynomial of degree `m` is a chain map of degree `2 m`. -/
noncomputable def scalarMap {p : SymPoly N ℤ} {m : ℕ} (hp : p.1.IsHomogeneous m) :
    GradedChainMap N D D (2 * m) where
  toFun i := LinearMap.lsmul (SymPoly N ℤ) (D.Chain N ℤ i) p
  comm i i' := LinearMap.ext fun x => (D.differential N ℤ i i').map_smul p x
  shifts i j x hx := by
    intro r _
    have h := StateSpace.smul_mem_part N ℤ hp (hx r trivial)
    show p • x r ∈ StateSpace.part N ℤ (D.resolution r.1) (j + 2 * m - D.stateShift N r.1)
    rwa [show j + 2 * m - D.stateShift N r.1 = j - D.stateShift N r.1 + 2 * m by ring]

set_option maxHeartbeats 1000000 in
/-- Multiplication by an integer induces that multiple. -/
theorem homologyMap_scalarMap (c : ℤ) (hc : (c : SymPoly N ℤ).1.IsHomogeneous 0) :
    (scalarMap D hc).homologyMap k = (c : k) • LinearMap.id := ext_classes fun i j y => by
  refine (homologyMap_mk _ i j y).trans ?_
  refine (lof_mk_congr N k D (by simp : j + 2 * (0 : ℕ) = j) _ ((c : k) • y) ?_).trans ?_
  · show (scalarMap D hc).specialMap k i y.1 = (c : k) • y.1
    generalize y.1 = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, smul_add]
    | tmul a b =>
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [GradedChainMap.specialMap_tmul_mk]
      show a ⊗ₜ[ℤ] Submodule.Quotient.mk ((c : SymPoly N ℤ) • b) = _
      rw [Int.cast_smul_eq_zsmul, Submodule.Quotient.mk_smul, TensorProduct.tmul_smul,
        Int.cast_smul_eq_zsmul]
  · exact (KhR.of N k D i j).map_smul (c : k) (Submodule.Quotient.mk y)

set_option maxHeartbeats 1000000 in
/-- Multiplication by a polynomial without constant term induces zero: the variables are zero. -/
theorem homologyMap_scalarMap_eq_zero {p : SymPoly N ℤ} {m : ℕ} (hp : p.1.IsHomogeneous m)
    (h0 : MvPolynomial.constantCoeff p.1 = 0) :
    (scalarMap D hp).homologyMap k = 0 := ext_classes fun i j y => by
  refine (homologyMap_mk _ i j y).trans ?_
  have hy : ((scalarMap D hp).cycleMap k i j y) = 0 := by
    refine Subtype.ext ?_
    show (scalarMap D hp).specialMap k i y.1 = 0
    generalize y.1 = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | tmul a b =>
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      have hmem : (scalarMap D hp).toFun i b ∈
          augmentationIdeal N ℤ • (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i)) := by
        refine Submodule.smul_mem_smul (N := (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i))) ?_
          Submodule.mem_top
        exact h0
      rw [GradedChainMap.specialMap_tmul_mk, (Submodule.Quotient.mk_eq_zero _).2 hmem,
        TensorProduct.tmul_zero]
  rw [hy]
  exact LinearMap.map_zero _

/-- The identity is a chain map of degree zero, also where the differential is not zero. -/
theorem exists_identity : ∀ (N : ℕ) (D : DrawnDiagram),
    ∃ f : GradedChainMap N D D 0, ∀ i, f.toFun i = LinearMap.id := fun _ _ =>
  ⟨⟨fun _ => LinearMap.id, fun _ _ => rfl, fun i j x hx => by simpa using hx⟩, fun _ => rfl⟩

/-- Multiplication by `x₁` for `gl_1` is a chain map of degree two of the empty diagram. -/
theorem exists_degree_two : ∀ p : SymPoly 1 ℤ, p.1.IsHomogeneous 1 →
    ∃ f : GradedChainMap 1 emptyDiagram emptyDiagram 2, ∀ i x, f.toFun i x = p • x := fun p hp =>
  ⟨{ toFun := (scalarMap emptyDiagram hp).toFun
     comm := (scalarMap emptyDiagram hp).comm
     shifts := fun i j x hx => by simpa using (scalarMap emptyDiagram hp).shifts i j x hx },
    fun _ _ => rfl⟩

/-- The chains graded as by the crossing complexes with `q` at the thick positive and `q⁻¹` at the
thick negative web: at a resolution of homological degree `h` the foams of degree `j + h`, the
piece of a web shifted by `q ^ (-h)`. -/
noncomputable def framedChainPart (N : ℕ) (D : DrawnDiagram) (i j : ℤ) :
    Submodule ℤ (D.ReducedChain N ℤ i) :=
  (Submodule.pi Set.univ fun r : {r : D.State // D.stateDegree r = i} =>
      StateSpace.part N ℤ (D.resolution r.1) (j + D.stateDegree r.1)).map
    ((Submodule.mkQ (augmentationIdeal N ℤ •
      (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i)))).restrictScalars ℤ)

set_option maxHeartbeats 1000000 in
/-- Over `ℤ` the summand at `(i, j)` is the homology in the bidegree `(i, j)` of the complex of
foams at zero, nothing tensored, graded by the crossing complexes. -/
theorem summand_equiv_framed (N : ℕ) (D : DrawnDiagram) (hD : D.IsUncoloured) (i j : ℤ) :
    Nonempty (summand N ℤ D (i, j) ≃ₗ[ℤ]
      BigradedHomology (fun a b => (D.reducedDifferential N ℤ a b).restrictScalars ℤ)
        (framedChainPart N D) i j) := by
  rw [summand_eq_part]
  set c : ℤ := ((N : ℤ) - 1) * ∑ c, D.crossingSign c with hc
  obtain ⟨e⟩ := nonempty_part_equiv N ℤ D (i, j + c)
  have hP : ∀ a j, D.chainPart N ℤ a (j + c) =
      Submodule.pi Set.univ fun r : {r : D.State // D.stateDegree r = a} =>
        StateSpace.part N ℤ (D.resolution r.1) (j + D.stateDegree r.1) := fun a j => by
    have h : ∀ r : {r : D.State // D.stateDegree r = a},
        j + c - D.stateShift N r.1 = j + D.stateDegree r.1 := fun r => by
      have := stateShift_sub_writhe D (N := N) hD r.1
      linarith [hc]
    simp only [chainPart, h]
  obtain ⟨e'⟩ := nonempty_bigradedHomology_equiv (L := ℤ)
    (d := D.specialDifferential N ℤ ℤ) (P := fun a j => D.specialPart N ℤ ℤ a (j + c))
    (d' := fun a b => (D.reducedDifferential N ℤ a b).restrictScalars ℤ)
    (Q := framedChainPart N D)
    (fun a => (TensorProduct.lid ℤ (D.ReducedChain N ℤ a)).toAddEquiv.toIntLinearEquiv)
    (fun a b x => by
      let E : ∀ a, D.SpecialChain N ℤ ℤ a ≃ₗ[ℤ] D.ReducedChain N ℤ a := fun a =>
        (TensorProduct.lid ℤ (D.ReducedChain N ℤ a)).toAddEquiv.toIntLinearEquiv
      let u := (E b).toLinearMap.comp (D.specialDifferential N ℤ ℤ a b)
      let v := ((D.reducedDifferential N ℤ a b).restrictScalars ℤ).comp (E a).toLinearMap
      show u x = v x
      induction x using TensorProduct.induction_on with
      | zero => exact u.map_zero.trans v.map_zero.symm
      | add x y hx hy =>
        exact (u.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (v.map_add x y).symm)
      | tmul m x =>
        show m • D.reducedDifferential N ℤ a b x = D.reducedDifferential N ℤ a b (m • x)
        exact (map_zsmul (D.reducedDifferential N ℤ a b) m x).symm)
    (fun a j => by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        simp only [DrawnDiagram.specialPart, hP, Submodule.baseChange_eq_span] at hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨q, hq, rfl⟩ := hz
          show (1 : ℤ) • q ∈ framedChainPart N D a j
          rw [one_zsmul]
          exact hq
        | zero => exact (congrArg (· ∈ framedChainPart N D a j) (map_zero _)).mpr (zero_mem _)
        | add z w _ _ hz hw =>
          exact (congrArg (· ∈ framedChainPart N D a j) (map_add _ z w)).mpr (add_mem hz hw)
        | smul m z _ hz =>
          exact (congrArg (· ∈ framedChainPart N D a j) (map_zsmul _ m z)).mpr
            (Submodule.smul_mem _ m hz)
      · intro q hq
        refine ⟨(1 : ℤ) ⊗ₜ[ℤ] q, ?_, one_zsmul q⟩
        rw [framedChainPart, ← hP] at hq
        exact Submodule.tmul_mem_baseChange_of_mem _ hq) i j
  exact ⟨e.trans e'⟩

end examples

section values

/-- Over every ring the empty diagram has homology in the bidegree `(0, 0)`. -/
theorem empty_part_nontrivial (N : ℕ) (k : Type) [CommRing k] [Nontrivial k] :
    Nontrivial (KhR.part N k emptyDiagram (0, 0)) := by
  obtain ⟨e'⟩ := nonempty_part_equiv N k emptyDiagram (0, 0)
  have := Crossingless.nontrivial_empty N k
  exact e'.toEquiv.nontrivial

/-- The homology of the empty diagram is not zero, over every nontrivial ring. -/
theorem empty_nontrivial : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k],
    Nontrivial (KhR N k emptyDiagram) := by
  intro N k _ _
  have := empty_part_nontrivial N k
  exact Function.Injective.nontrivial
    (f := Subtype.val (p := (· ∈ KhR.part N k emptyDiagram (0, 0))))
    Subtype.val_injective

/-- Over `ℚ` the empty diagram has one line, in the bidegree `(0, 0)`. -/
theorem empty_finrank (N : ℕ) (j : ℤ) :
    Module.finrank ℚ (KhR.part N ℚ emptyDiagram (0, j)) = if j = 0 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_part_equiv N ℚ emptyDiagram (0, j)
  obtain ⟨e'⟩ := emptyDiagram.nonempty_specialHomology_rat N 0 j
  exact (e.trans e').finrank_eq.trans (HomologyTest.specialHomology_empty N j)

/-- The empty diagram has nothing in other homological degrees. -/
theorem empty_part_eq_bot (N : ℕ) (k : Type) [CommRing k] {p : ℤ × ℤ} (hp : p.1 ≠ 0) :
    Subsingleton (KhR.part N k emptyDiagram p) := by
  obtain ⟨e⟩ := nonempty_part_equiv N k emptyDiagram p
  obtain ⟨e'⟩ := Crossingless.nonempty_homology_crossingless N k emptyDiagram rfl p.1 p.2
  have := HomologyTest.chain_subsingleton N ℤ emptyDiagram rfl hp
  have : Subsingleton (emptyDiagram.ReducedChain N ℤ p.1) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  exact (e.trans e').toEquiv.subsingleton

/-- The `N` classes of the unknot: for every `i < N` and over every nontrivial ring the diamond has
homology in the bidegree `(0, 1 - N + 2 i)`, where the cup with `i` dots carries the unit and the
cap with the other `N - 1 - i` brings it back up to sign. -/
theorem diamond_part_nontrivial : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k] (i : ℕ),
    i < N → Nontrivial (KhR.part N k (DrawnCurves.diamond true 1 one_pos)
      (0, 1 - (N : ℤ) + 2 * i)) := by
  intro N k _ _ i hi
  obtain ⟨F, hF⟩ := (exists_cup_cap_chainMaps N i).1
  obtain ⟨G, hG⟩ := (exists_cup_cap_chainMaps N (N - 1 - i)).2
  have h : (G.homologyMap k).comp (F.homologyMap k) = -LinearMap.id :=
    homologyMap_comp_eq_neg_id k F G (by omega) <|
      Crossingless.toFun_comp_eq_neg_id rfl rfl F G fun r s => by
        rw [hF, hG]
        exact (isDiamondWeb_resolution s).capMap_comp_cupMap (diamond_resolution_facts r s).1
          (by omega) (emptyDiagram.hasIntegralSplitting_resolution N r)
          ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution N s)
  have hinj : Function.Injective (F.homologyMap k) := fun x y e => neg_injective
    ((LinearMap.congr_fun h x).symm.trans
      ((congrArg (G.homologyMap k) e).trans (LinearMap.congr_fun h y)))
  obtain ⟨a, b, hab⟩ := (empty_part_nontrivial N k).exists_pair_ne
  have hm : ∀ c : KhR.part N k emptyDiagram (0, 0), F.homologyMap k c.1 ∈
      KhR.part N k (DrawnCurves.diamond true 1 one_pos) (0, 1 - (N : ℤ) + 2 * i) := fun c => by
    rw [show (1 - (N : ℤ) + 2 * i) = 0 + (2 * (i : ℤ) - ((N : ℤ) - 1)) by ring]
    exact homologyMap_mem_part F (0, 0) c.2
  exact nontrivial_of_ne ⟨_, hm a⟩ ⟨_, hm b⟩ fun e =>
    hab (Subtype.ext (hinj (congrArg Subtype.val e)))

/-- The diamond has nothing outside those `N` bidegrees. -/
theorem diamond_part_eq_bot (N : ℕ) (k : Type) [CommRing k] {p : ℤ × ℤ}
    (hp : ∀ i : ℕ, i < N → p ≠ (0, 1 - (N : ℤ) + 2 * i)) :
    Subsingleton (KhR.part N k (DrawnCurves.diamond true 1 one_pos) p) := by
  obtain ⟨a, j⟩ := p
  obtain ⟨e⟩ := nonempty_part_equiv N k (DrawnCurves.diamond true 1 one_pos) (a, j)
  obtain ⟨e'⟩ := Crossingless.nonempty_homology_crossingless N k
    (DrawnCurves.diamond true 1 one_pos) rfl a j
  by_cases ha : a = 0
  · subst ha
    have h := Crossingless.specialPart_diamond_eq_bot N k (j := j)
      fun i hi hj => hp i hi (by rw [hj]; exact Prod.ext rfl (by ring))
    exact ((e.trans e').trans (LinearEquiv.ofEq _ _ h)).toEquiv.subsingleton
  · have := HomologyTest.chain_subsingleton N ℤ (DrawnCurves.diamond true 1 one_pos) rfl ha
    have : Subsingleton ((DrawnCurves.diamond true 1 one_pos).ReducedChain N ℤ a) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    exact (e.trans e').toEquiv.subsingleton

/-- For `gl_3` the unknot has one line in each of the degrees `q²`, `1`, `q⁻²` at homological
degree `0`. -/
theorem circle_finrank (j : ℤ) :
    Module.finrank ℚ (KhR.part 3 ℚ (circleDiagram 1 one_pos) (0, j)) =
      if j = 2 ∨ j = 0 ∨ j = -2 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_part_equiv 3 ℚ (circleDiagram 1 one_pos) (0, j)
  obtain ⟨e'⟩ := (circleDiagram 1 one_pos).nonempty_specialHomology_rat 3 0 j
  exact (e.trans e').finrank_eq.trans (HomologyTest.circle_homology.2 j)

/-- The two degrees are not interchanged: the unknot has nothing in the bidegree `(2, 0)`. -/
theorem circle_two_zero : Subsingleton (KhR.part 3 ℚ (circleDiagram 1 one_pos) (2, 0)) := by
  obtain ⟨e⟩ := nonempty_part_equiv 3 ℚ (circleDiagram 1 one_pos) (2, 0)
  obtain ⟨e'⟩ := Crossingless.nonempty_homology_crossingless 3 ℚ (circleDiagram 1 one_pos) rfl 2 0
  have := HomologyTest.chain_subsingleton 3 ℤ (circleDiagram 1 one_pos) rfl
    (show (2 : ℤ) ≠ 0 by decide)
  have : Subsingleton ((circleDiagram 1 one_pos).ReducedChain 3 ℤ 2) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  exact (e.trans e').toEquiv.subsingleton

/-- A positive curl has for `gl_2` the line `q` of the unknot in homological degree `0`, and
nothing in the bidegree `(-1, 1)`. -/
theorem curl_finrank :
    Module.finrank ℚ (KhR.part 2 ℚ (curl true 1 one_pos) (0, 1)) = 1 ∧
      Subsingleton (KhR.part 2 ℚ (curl true 1 one_pos) (-1, 1)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_part_equiv 2 ℚ (curl true 1 one_pos) (0, 1)
    obtain ⟨e'⟩ := (curl true 1 one_pos).nonempty_specialHomology_rat 2 0 1
    exact (e.trans e').finrank_eq.trans HomologyTest.curl_specialHomology_zero.2
  · obtain ⟨e⟩ := nonempty_part_equiv 2 ℚ (curl true 1 one_pos) (-1, 1)
    obtain ⟨e'⟩ := (curl true 1 one_pos).nonempty_specialHomology_rat 2 (-1) 1
    have := HomologyTest.curl_specialHomology.2
    exact (e.trans e').toEquiv.subsingleton

/-- **The framing is seen**: for every `N ≥ 2` and over every field a positive curl has one line in
each of the summands at `(0, 2 i + 2 - 2 N)`, `i < N`, and nothing else.  These are the degrees of
the unknot less `N - 1`. -/
theorem finrank_summand_curl : ∀ (N : ℕ), 2 ≤ N → ∀ (k : Type) [Field k] (p : ℤ × ℤ),
    Module.finrank k
        (LinearMap.range (DirectSum.lof k (ℤ × ℤ) _ p : _ →ₗ[k] KhR N k (curl true 1 one_pos))) =
      if ∃ i < N, p = (0, 2 * (i : ℤ) + 2 - 2 * N) then 1 else 0 := by
  rintro N hN k _ ⟨a, b⟩
  have hs : ∀ c, (curl true 1 one_pos).crossingSign c = 1 := fun c =>
    if_pos (by simp [IsPositive, det2])
  have h1 : (∑ c, (curl true 1 one_pos).crossingSign c) = 1 := by
    rw [Finset.sum_congr rfl fun c _ => hs c]
    rfl
  show Module.finrank k (summand N k (curl true 1 one_pos) (a, b)) = _
  rw [summand_eq_part, h1, mul_one]
  split_ifs with hp
  · obtain ⟨i, hi, hp⟩ := hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [show (2 * (i : ℤ) + 2 - 2 * N) + ((N : ℤ) - 1) = 2 * i + 1 - N by ring]
    exact DrawnExamples.finrank_part_curl hN k hi
  · have : Subsingleton (KhR.part N k (curl true 1 one_pos) (a, b + ((N : ℤ) - 1))) :=
      DrawnExamples.subsingleton_part_curl hN k fun h1 i hi h2 =>
        hp ⟨i, hi, Prod.ext h1 (by simp only at h2 ⊢; omega)⟩
    exact Module.finrank_zero_of_subsingleton

/-- The zero maps between the empty diagram and a circle coloured above `N` are not inverse up to
homotopy. -/
theorem not_isHomotopyInverse_zero (N : ℕ)
    (f : GradedChainMap N emptyDiagram (circleDiagram (N + 1) N.succ_pos) 0)
    (g : GradedChainMap N (circleDiagram (N + 1) N.succ_pos) emptyDiagram 0) :
    ¬ f.IsHomotopyInverse g := fun h => by
  obtain ⟨a, b, hab⟩ := (empty_part_nontrivial N ℚ).exists_pair_ne
  have hz : ∀ z : KhR N ℚ (circleDiagram (N + 1) N.succ_pos), z = 0 := fun z => by
    induction z using KhR.induction_on with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | of i j v =>
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      have := HomologyTest.circle_chain_subsingleton N ℤ i
      have : Subsingleton ((circleDiagram (N + 1) N.succ_pos).ReducedChain N ℤ i) :=
        (Submodule.Quotient.mk_surjective _).subsingleton
      have hy : y = 0 := Subsingleton.elim _ _
      subst hy
      exact map_zero _
  refine hab (Subtype.ext ?_)
  refine (homologyMap_bijective (k := ℚ) f g h).1 ?_
  rw [hz (f.homologyMap ℚ a.1), hz (f.homologyMap ℚ b.1)]

end values

/-- Between different diagrams: the chain map of a first move from a strand to a curl of either
sign has degree `0` and maps each bidegree of homology onto that bidegree, a cup has degree
`1 - N` and is injective on homology, and a saddle has degree `N - 1` and is not zero. -/
theorem exists_chainMaps : ∀ (N : ℕ), 2 ≤ N → ∀ (k : Type) [CommRing k] (pos : Bool),
    (∃ f : GradedChainMap N StandardCurl.strand (StandardCurl.curl pos) 0, ∀ p,
      (KhR.part N k StandardCurl.strand p).map (f.homologyMap k) =
        KhR.part N k (StandardCurl.curl pos) p) ∧
    (∃ f : GradedChainMap N emptyDiagram (DrawnCurves.diamond true 1 one_pos) (1 - (N : ℤ)),
      Function.Injective (f.homologyMap k)) ∧
    ∃ f : GradedChainMap N Saddle.rectangle Saddle.squares ((N : ℤ) - 1),
      ∃ i, f.toFun i ≠ 0 := by
  intro N hN k _ pos
  obtain ⟨f, hf⟩ := StandardCurl.exists_isReidemeisterMap_curl hN pos
  obtain ⟨g, -, hinv⟩ := hf.exists_inverse
  obtain ⟨-, h2⟩ := homologyMap_homotopyInverse N k _ _ f g hinv
  obtain ⟨T, F, G, -, hF⟩ := exists_flatMap_cup (N := N) (by omega)
  obtain ⟨T', F', -, r, r', hr⟩ := exists_flatMap_saddle (N := N) (by omega)
  refine ⟨⟨f, fun p => le_antisymm ?_ fun y hy => ?_⟩, ⟨F, (hF k).2⟩, F',
    Saddle.rectangle.stateDegree r, fun e => hr ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using homologyMap_mem_part f p hx
  · exact ⟨g.homologyMap k y, by simpa using homologyMap_mem_part g p hy,
      LinearMap.congr_fun h2 y⟩
  · unfold GradedChainMap.component
    split_ifs with hd
    · rw [e, LinearMap.zero_comp, LinearMap.comp_zero]
    · rfl

section mathlib

/-- The differentials of the complex of a diagram, in all pairs of degrees. -/
theorem complex_d (N : ℕ) (D : DrawnDiagram) (i i' : ℤ) :
    (D.complex N ℤ).1.d i i' = ModuleCat.ofHom (D.differential N ℤ i i') := by
  by_cases hi : i' = i + 1
  · subst hi
    exact CochainComplex.of_d (fun i => ModuleCat.of (SymPoly N ℤ) (D.Chain N ℤ i))
      (fun i => ModuleCat.ofHom (D.differential N ℤ i (i + 1))) i
  · rw [D.differential_eq_zero N ℤ hi, (D.complex N ℤ).1.shape i i' fun h => hi h.symm]
    rfl

/-- The morphism of complexes with given components that commute with the differentials. -/
noncomputable def complexHom {N : ℕ} {D D' : DrawnDiagram}
    (φ : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i)
    (h : ∀ i i', (D'.differential N ℤ i i').comp (φ i) =
      (φ i').comp (D.differential N ℤ i i')) :
    (D.complex N ℤ).1 ⟶ (D'.complex N ℤ).1 where
  f i := ModuleCat.ofHom (φ i)
  comm' i i' _ := by
    rw [complex_d, complex_d]
    exact ModuleCat.hom_ext (h i i')

/-- **Graded chain maps are morphisms of cochain complexes**: maps of the chains form one of degree
`d` exactly when they are the components of a morphism between the complexes of the diagrams that
moves the second grading by `d`. -/
theorem exists_toFun_eq_iff (N : ℕ) (D D' : DrawnDiagram) (d : ℤ)
    (φ : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i) :
    (∃ f : GradedChainMap N D D' d, f.toFun = φ) ↔
      (∃ F : (D.complex N ℤ).1 ⟶ (D'.complex N ℤ).1, ∀ i, F.f i = ModuleCat.ofHom (φ i)) ∧
        ∀ i j, ∀ x ∈ (D.complex N ℤ).2 i j, φ i x ∈ (D'.complex N ℤ).2 i (j + d) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨⟨complexHom f.toFun f.comm, fun i => rfl⟩, f.shifts⟩
  · rintro ⟨⟨F, hF⟩, h⟩
    refine ⟨⟨φ, fun i i' => ?_, h⟩, rfl⟩
    have e := F.comm i i'
    rw [complex_d, complex_d, hF, hF] at e
    exact congrArg ModuleCat.Hom.hom e

/-- The equation of a homotopy to the identity, in the complex of Mathlib and for the maps of the
chains. -/
theorem homotopy_comm_iff {N : ℕ} {D : DrawnDiagram} {F : (D.complex N ℤ).1 ⟶ (D.complex N ℤ).1}
    {H : ∀ i i', (D.complex N ℤ).1.X i ⟶ (D.complex N ℤ).1.X i'}
    {φ : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i}
    {h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i'}
    (hF : ∀ i, F.f i = ModuleCat.ofHom (φ i)) (hH : ∀ i i', H i i' = ModuleCat.ofHom (h i i'))
    (i : ℤ) :
    F.f i = dNext i H + prevD i H + (𝟙 (D.complex N ℤ).1 : _ ⟶ (D.complex N ℤ).1).f i ↔
      φ i - LinearMap.id = (D.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
        (h (i + 1) i).comp (D.differential N ℤ i (i + 1)) := by
  rw [dNext_eq H (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq H (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1), complex_d,
    complex_d, hF, hH, hH, sub_eq_iff_eq_add, add_comm ((D.differential N ℤ (i - 1) i).comp _)]
  exact ⟨fun e => congrArg ModuleCat.Hom.hom e, fun e => ModuleCat.hom_ext e⟩

/-- A homotopy to the identity that keeps the degree, as maps of the chains. -/
theorem exists_maps_of_homotopy {N : ℕ} {D : DrawnDiagram}
    (φ : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i)
    {F : (D.complex N ℤ).1 ⟶ (D.complex N ℤ).1} (e : Homotopy F (𝟙 (D.complex N ℤ).1))
    (hF : ∀ i, F.f i = ModuleCat.ofHom (φ i))
    (he : ∀ i,
      let u : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ (i - 1) := (e.hom i (i - 1)).hom
      KeepsDegree (u.restrictScalars ℤ) (D.chainPart N ℤ i) (D.chainPart N ℤ (i - 1))) :
    ∃ h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i',
      (∀ i i', i' + 1 ≠ i → h i i' = 0) ∧
      (∀ i i' j, ∀ x ∈ D.chainPart N ℤ i j, h i i' x ∈ D.chainPart N ℤ i' j) ∧
      ∀ i, φ i - LinearMap.id = (D.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
        (h (i + 1) i).comp (D.differential N ℤ i (i + 1)) := by
  have h0 : ∀ i i', i' + 1 ≠ i → (e.hom i i').hom = 0 := fun i i' hi => by
    rw [e.zero i i' hi]
    rfl
  refine ⟨fun i i' => (e.hom i i').hom, h0, fun i i' j x hx => ?_, fun i =>
    (homotopy_comm_iff hF (fun _ _ => rfl) i).1 (e.comm i)⟩
  by_cases hi : i' + 1 = i
  · obtain rfl : i' = i - 1 := by omega
    exact he i j ⟨x, hx, rfl⟩
  · have h := LinearMap.congr_fun (h0 i i' hi) x
    exact h ▸ Submodule.zero_mem _

/-- **Two diagrams have graded chain maps that are inverse up to homotopy exactly when they are
homotopy equivalent** as complexes of graded modules, by a homotopy equivalence of Mathlib. -/
theorem exists_isHomotopyInverse_iff (N : ℕ) (D D' : DrawnDiagram) :
    (∃ (f : GradedChainMap N D D' 0) (g : GradedChainMap N D' D 0), f.IsHomotopyInverse g) ↔
      GradedHomotopyEquivalent N ℤ D D' := by
  constructor
  · rintro ⟨f, g, ⟨h, h0, h1, h2⟩, h', h0', h1', h2'⟩
    refine ⟨{ hom := complexHom f.toFun f.comm
              inv := complexHom g.toFun g.comm
              homotopyHomInvId :=
                { hom := fun i i' => ModuleCat.ofHom (h i i')
                  zero := fun i i' hi => congrArg ModuleCat.ofHom (h0 i i' hi)
                  comm := fun i => (homotopy_comm_iff
                    (φ := fun i => (g.toFun i).comp (f.toFun i)) (fun _ => rfl)
                    (fun _ _ => rfl) i).2 (h2 i) }
              homotopyInvHomId :=
                { hom := fun i i' => ModuleCat.ofHom (h' i i')
                  zero := fun i i' hi => congrArg ModuleCat.ofHom (h0' i i' hi)
                  comm := fun i => (homotopy_comm_iff
                    (φ := fun i => (f.toFun i).comp (g.toFun i)) (fun _ => rfl)
                    (fun _ _ => rfl) i).2 (h2' i) } }, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro j _ ⟨x, hx, rfl⟩
      exact (add_zero j ▸ f.shifts i j x hx : f.toFun i x ∈ D'.chainPart N ℤ i j)
    · rintro j _ ⟨x, hx, rfl⟩
      exact (add_zero j ▸ g.shifts i j x hx : g.toFun i x ∈ D.chainPart N ℤ i j)
    · rintro j _ ⟨x, hx, rfl⟩
      exact h1 i (i - 1) j x hx
    · rintro j _ ⟨x, hx, rfl⟩
      exact h1' i (i - 1) j x hx
  · rintro ⟨e, he⟩
    let f : GradedChainMap N D D' 0 :=
      { toFun := fun i => (e.hom.f i).hom
        comm := fun i i' => by
          have h := e.hom.comm i i'
          rw [complex_d, complex_d] at h
          exact congrArg ModuleCat.Hom.hom h
        shifts := fun i j x hx => (add_zero j).symm ▸ (he i).1 j ⟨x, hx, rfl⟩ }
    let g : GradedChainMap N D' D 0 :=
      { toFun := fun i => (e.inv.f i).hom
        comm := fun i i' => by
          have h := e.inv.comm i i'
          rw [complex_d, complex_d] at h
          exact congrArg ModuleCat.Hom.hom h
        shifts := fun i j x hx => (add_zero j).symm ▸ (he i).2.1 j ⟨x, hx, rfl⟩ }
    exact ⟨f, g, exists_maps_of_homotopy _ e.homotopyHomInvId (fun _ => rfl)
      fun i => (he i).2.2.1, exists_maps_of_homotopy _ e.homotopyInvHomId (fun _ => rfl)
      fun i => (he i).2.2.2⟩

end mathlib

end FoamCat.LinkHomologyTest

namespace Supplements.LinkHomologyTest

open FoamCat FoamCat.LinkHomologyTest GlFoam GlFoam.DrawnDiagram GlFoam.Witness TensorProduct

set_option maxSynthPendingDepth 3

set_option synthInstance.maxHeartbeats 400000 in
/-- Over every ring the empty diagram has no homology outside the bidegree `(0, 0)`: the symmetric
polynomials of positive degree are set to zero. -/
theorem empty_part_subsingleton : ∀ (N : ℕ) (k : Type) [CommRing k] (j : ℤ), j ≠ 0 →
    Subsingleton (KhR.part N k emptyDiagram (0, j)) := by
  intro N k _ j hj
  obtain ⟨e⟩ := nonempty_part_equiv N k emptyDiagram (0, j)
  obtain ⟨e'⟩ := Crossingless.nonempty_homology_crossingless N k emptyDiagram rfl 0 j
  suffices h : emptyDiagram.specialPart N ℤ k 0 j = ⊥ from
    ((e.trans e').trans (LinearEquiv.ofEq _ _ h)).toEquiv.subsingleton
  have h0 : (emptyDiagram.chainPart N ℤ 0 j).map ((Submodule.mkQ (augmentationIdeal N ℤ •
      (⊤ : Submodule (SymPoly N ℤ) (emptyDiagram.Chain N ℤ 0)))).restrictScalars ℤ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    let r₀ : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} :=
      ⟨fun c => c.elim0, by simp [stateDegree]⟩
    have hr : ∀ r, r = r₀ := fun r => Subtype.ext (funext fun c => c.elim0)
    obtain ⟨f, hf⟩ :=
      HomologyTest.exists_equiv_symPoly N ℤ (Crossingless.emptyDiagram_resolution r₀.1)
    have hs : emptyDiagram.stateShift N r₀.1 = 0 := by simp [stateShift]
    have hm := (hf j (x r₀)).1 (by simpa [hs] using hx r₀ trivial)
    let u : emptyDiagram.Chain N ℤ 0 := fun r => (hr r).symm ▸ f.symm 1
    have hxu : x = f (x r₀) • u := funext fun r => by
      rw [hr r]
      show x r₀ = f (x r₀) • f.symm 1
      rw [← map_smul, smul_eq_mul, mul_one, f.symm_apply_apply]
    rw [hxu]
    refine Submodule.smul_mem_smul (N := (⊤ : Submodule (SymPoly N ℤ) (emptyDiagram.Chain N ℤ 0)))
      ?_ Submodule.mem_top
    show MvPolynomial.constantCoeff (f (x r₀)).1 = 0
    by_contra h
    have := hm 0 (MvPolynomial.mem_support_iff.2 h)
    simp at this
    exact hj this.symm
  rw [specialPart, h0, Submodule.baseChange_bot]

/-- Where the neighbouring homological degrees have no chains of the same quantum degree, the
homology over `ℚ` is all of the chains. -/
theorem finrank_part_isolated (D : DrawnDiagram) (N : ℕ) (i j : ℤ)
    (h : (D.chainRank N (i - 1)).coeff j = 0) (h' : (D.chainRank N (i + 1)).coeff j = 0) :
    (Module.finrank ℚ (KhR.part N ℚ D (i, j)) : ℤ) = (D.chainRank N i).coeff j := by
  have hz : ∀ a, (D.chainRank N a).coeff j = 0 → Subsingleton (D.specialPart N ℤ ℚ a j) :=
    fun a ha => by
      obtain ⟨hf, h1⟩ := finrank_specialPart D N a j
      exact Module.finrank_zero_iff.1 (by exact_mod_cast h1.trans ha)
  have h0 := hz _ h
  have h1 := hz _ h'
  set S := D.specialPart N ℤ ℚ i j ⊓ LinearMap.ker (D.specialDifferential N ℤ ℚ i (i + 1))
  have hS : S = D.specialPart N ℤ ℚ i j := inf_eq_left.2 fun w hw => by
    have hm := D.map_specialDifferential_le N ℤ ℚ i j ⟨w, hw, rfl⟩
    exact congrArg Subtype.val (Subsingleton.elim (α := D.specialPart N ℤ ℚ (i + 1) j) ⟨_, hm⟩ 0)
  have hB : ((D.specialPart N ℤ ℚ (i - 1) j).map (D.specialDifferential N ℤ ℚ (i - 1) i)).comap
      S.subtype = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    obtain ⟨y, hy, hyw⟩ := hw
    have : y = 0 := congrArg Subtype.val
      (Subsingleton.elim (α := D.specialPart N ℤ ℚ (i - 1) j) ⟨y, hy⟩ 0)
    exact Subtype.ext (hyw.symm.trans (by rw [this, map_zero]; rfl))
  obtain ⟨e⟩ := nonempty_part_equiv N ℚ D (i, j)
  rw [← (finrank_specialPart D N i j).2, e.finrank_eq]
  exact congrArg _ (((Submodule.quotEquivOfEqBot _ hB).trans (LinearEquiv.ofEq _ _ hS)).finrank_eq)

/-- The positive Hopf link has for `gl_2` a line in the bidegree `(-2, 6)` and one in `(0, 0)`, so
neither degree is turned round. -/
theorem hopf_finrank :
    Module.finrank ℚ (KhR.part 2 ℚ (twoCircles true 1 1 one_pos one_pos) (-2, 6)) = 1 ∧
      Module.finrank ℚ (KhR.part 2 ℚ (twoCircles true 1 1 one_pos one_pos) (0, 0)) = 1 := by
  constructor
  · have h := finrank_part_isolated (twoCircles true 1 1 one_pos one_pos) 2 (-2) 6
    simp only [hopf_coeff] at h
    norm_num at h
    exact h
  · have h := finrank_part_isolated (twoCircles true 1 1 one_pos one_pos) 2 0 0
    simp only [hopf_coeff] at h
    norm_num at h
    exact h

section unknot

open Supplements.Unknot Supplements.LatticeStep KhovanovStudies.LasagnaAlgebra Polynomial

/-- **The unknot.**  Over every ring `k` its homology is the Frobenius algebra `k[X] / (X ^ N)`: a
disc with `i` dots is `X ^ i`, the pair of pants from two circles to one multiplies, and the cap
takes the coefficient of `X ^ (N - 1)`, with the sign of a sphere with `N - 1` dots. -/
theorem unknot_frobenius : ∀ (N : ℕ) (k : Type) [CommRing k],
    ∃ φ : k[X] →ₗ[k] KhR N k whole, Function.Surjective φ ∧ (∀ p, φ p = 0 ↔ X ^ N ∣ p) ∧
      (∀ i : ℕ, ∃ F : GradedChainMap N emptyDiagram whole (2 * i - (N - 1)),
        IsStepMap hexagon (0, 0) i F ∧ F.homologyMap k (emptyUnit N k) = φ (X ^ i)) ∧
      (∃ F : GradedChainMap N both whole (N - 1), IsStepMap square (0, 0) 0 F ∧ ∀ i j : ℕ,
        ∃ (F₁ : GradedChainMap N emptyDiagram left (2 * i - (N - 1)))
          (F₂ : GradedChainMap N left both (2 * j - (N - 1))),
          IsStepMap leftPolygon (-3, 0) i F₁ ∧ IsStepMap rightPolygon (3, 0) j F₂ ∧
            F.homologyMap k (F₂.homologyMap k (F₁.homologyMap k (emptyUnit N k))) =
              φ (X ^ i * X ^ j)) ∧
      ∃ G : GradedChainMap N whole emptyDiagram (1 - N), IsStepMap (hexagon ∘ Fin.rev) (0, 0) 0 G ∧
        ∀ i : ℕ, G.homologyMap k (φ (X ^ i)) = if i + 1 = N then -emptyUnit N k else 0 :=
  fun N k _ => exists_frobenius N k

end unknot

/-- **The homology categorifies the `gl_N` invariant**: over `ℚ` the graded Euler characteristic of
the summands of a diagram of writhe `w` is the invariant of Murakami, Ohtsuki and Yamada divided by
`q ^ ((N - 1) w)`, as for the blackboard framed link. -/
theorem euler_characteristic : ∀ (N : ℕ) (D : DrawnDiagram),
    ∑ᶠ p : ℤ × ℤ, LaurentPolynomial.C (((p.1.negOnePow : ℤˣ) : ℤ) * (Module.finrank ℚ
        (LinearMap.range (DirectSum.lof ℚ (ℤ × ℤ) _ p : _ →ₗ[ℚ] KhR N ℚ D)) : ℤ)) *
          LaurentPolynomial.T p.2 =
      D.colouredMOYInvariant N *
        LaurentPolynomial.T (-(((N : ℤ) - 1) * ∑ c, D.crossingSign c)) :=
  EulerCharacteristic.finsum_finrank_summand

end Supplements.LinkHomologyTest
