/-
The map from tuples of values on generators to the irreducible locus.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.ClassMap
import Canon.Lemmas.Casson.Sign.LocalSign
import Canon.Lemmas.SU2Rep.LocusMap
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.MeetingRegion

/-!
# The irreducible locus as a quotient of tuples

For generators `c` of a group an irreducible representation is a tuple of matrices, its values on
them.  The class of the representation of a tuple depends smoothly on the entries of the tuple,
its fibres are the conjugacy classes, and near every class there is a section with smooth entries.
For standard generators of a surface group this gives a class map on the tuples that satisfy the
relation, in the sense of `Casson.HeegaardLift.IsClassMap`.

## Main definitions and results

* `Casson.HeegaardLocus.IsIrreducibleValues c x`: `x` lists the values of an irreducible
  representation on `c`.
* `Casson.HeegaardLocus.tupleClass c`: the class of the representation of a tuple.
* `Casson.HeegaardLocus.exists_extension_tupleClass`,
  `Casson.HeegaardLocus.exists_section_tupleClass`: smoothness and smooth sections.
* `Casson.HeegaardLocus.isIrreducibleValues_letters_iff`,
  `Casson.HeegaardLocus.isIrreducibleValues_freeGroupBasis_iff`: which tuples occur.
* `Casson.HeegaardLocus.isClassMap_surfaceClass`: the class map of a surface.
-/

noncomputable section

open Matrix Set Topology
open scoped Manifold ContDiff

namespace Casson.HeegaardLocus

open SU2Rep
open Casson.HeegaardSign (letters)
open Canon.CassonHeegaard (SUTwoTuple entries IsIrreducibleTuple surfaceRepresentations)

variable {Γ : Type*} [Group Γ] {n g : ℕ}

section General

variable {κ : Type*} (c : κ → Γ)

/-- The tuple `x` lists the values on `c` of an irreducible representation. -/
def IsIrreducibleValues (x : SUTwoTuple κ) : Prop :=
  ∃ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, (∀ k, ρ (c k) = x k) ∧ IsIrreducible ρ

/-- A representation with the values of a tuple of `IsIrreducibleValues`. -/
def tupleRep (x : {x : SUTwoTuple κ // IsIrreducibleValues c x}) :
    Γ →* specialUnitaryGroup (Fin 2) ℂ :=
  x.2.choose

/-- The class of the representation with the values of a tuple. -/
def tupleClass (x : {x : SUTwoTuple κ // IsIrreducibleValues c x}) : irreducibleLocus Γ :=
  ⟨RepSpace.mk (tupleRep c x), mk_mem_irreducibleLocus_iff.2 x.2.choose_spec.2⟩

/-- The values of the representation of a tuple. -/
theorem tupleRep_apply (x : {x : SUTwoTuple κ // IsIrreducibleValues c x}) (k : κ) :
    tupleRep c x (c k) = x.1 k :=
  x.2.choose_spec.1 k

variable {c} (hc : Function.Surjective (FreeGroup.lift c))
include hc

/-- A representation is determined by its values on generators. -/
theorem hom_ext_of_surjective {ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ k, ρ (c k) = σ (c k)) : ρ = σ := by
  ext1 γ
  obtain ⟨w, rfl⟩ := hc γ
  exact DFunLike.congr_fun
    (FreeGroup.ext_hom (ρ.comp (FreeGroup.lift c)) (σ.comp (FreeGroup.lift c))
      fun k => by simpa using h k) w

omit hc in
/-- The value of a representation of a tuple at a word. -/
theorem tupleRep_lift (x : {x : SUTwoTuple κ // IsIrreducibleValues c x}) (w : FreeGroup κ) :
    tupleRep c x (FreeGroup.lift c w) = FreeGroup.lift x.1 w :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((tupleRep c x).comp (FreeGroup.lift c))
    (FreeGroup.lift x.1) fun k => by simpa using tupleRep_apply c x k) w

/-- The class of a tuple is the class of every representation with its values. -/
theorem tupleClass_eq {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) (x : {x : SUTwoTuple κ // IsIrreducibleValues c x})
    (hx : ∀ k, ρ (c k) = x.1 k) : tupleClass c x = ⟨RepSpace.mk ρ, hρ⟩ :=
  Subtype.ext (congrArg RepSpace.mk
    (hom_ext_of_surjective hc fun k => (tupleRep_apply c x k).trans (hx k).symm))

/-- The fibres are the conjugacy classes. -/
theorem tupleClass_eq_iff (x y : {x : SUTwoTuple κ // IsIrreducibleValues c x}) :
    tupleClass c x = tupleClass c y ↔ ∃ k, Canon.CassonHeegaard.conjugate k x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := Quotient.exact (congrArg Subtype.val h)
    refine ⟨A, funext fun k => ?_⟩
    have h1 : A * tupleRep c x (c k) * A⁻¹ = tupleRep c y (c k) := DFunLike.congr_fun hA (c k)
    rw [tupleRep_apply, tupleRep_apply] at h1
    exact h1
  · rintro ⟨A, hA⟩
    have h : SU2Rep.conj A (tupleRep c x) = tupleRep c y := hom_ext_of_surjective hc fun k => by
      change A * tupleRep c x (c k) * A⁻¹ = _
      rw [tupleRep_apply, tupleRep_apply]
      exact congrFun hA k
    exact Subtype.ext (Quotient.sound (s := conjSetoid Γ) ⟨A, h⟩)

/-- The class depends continuously on the tuple. -/
theorem continuous_tupleClass : Continuous (tupleClass c) := by
  let := homTopology Γ
  refine Continuous.subtype_mk (continuous_repSpaceMk.comp ?_) _
  rw [isInducing_homTopology.continuous_iff]
  refine continuous_pi fun γ => ?_
  obtain ⟨w, rfl⟩ := hc γ
  have h : (fun x : {x : SUTwoTuple κ // IsIrreducibleValues c x} =>
      tupleRep c x (FreeGroup.lift c w)) = fun x => FreeGroup.lift x.1 w :=
    funext fun x => tupleRep_lift x w
  change Continuous fun x : {x : SUTwoTuple κ // IsIrreducibleValues c x} =>
    tupleRep c x (FreeGroup.lift c w)
  rw [h]
  exact (Canon.CassonHeegaard.continuous_lift_apply w).comp continuous_subtype_val

variable [Fintype κ] [HasTraceCharts Γ n]

/-- The class of a tuple extends smoothly to the entries near every tuple. -/
theorem exists_extension_tupleClass (x₀ : {x : SUTwoTuple κ // IsIrreducibleValues c x}) :
    ∃ O : Set (κ → Fin 2 → Fin 2 → ℂ), IsOpen O ∧ entries x₀.1 ∈ O ∧
      ∃ Q : (κ → Fin 2 → Fin 2 → ℂ) → irreducibleLocus Γ,
        ContMDiffOn 𝓘(ℝ, κ → Fin 2 → Fin 2 → ℂ) (𝓡 n) ∞ Q O ∧
          ∀ y : {x : SUTwoTuple κ // IsIrreducibleValues c x}, entries y.1 ∈ O →
            Q (entries y.1) = tupleClass c y := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) (tupleClass c x₀) with he
  choose w hw using fun j => hc (chartWords (n := n) (tupleClass c x₀) j)
  choose F hF hFw using fun j => Canon.CassonHeegaard.isSmoothValue_lift (κ := κ) (w j)
  set H : (κ → Fin 2 → Fin 2 → ℂ) → EuclideanSpace ℝ (Fin n) :=
    fun X => WithLp.toLp 2 fun j => (F j (0, X) 0 0 + F j (0, X) 1 1).re with hH
  have hHs : ContDiff ℝ ∞ H := by
    refine contDiff_euclidean.2 fun j => Complex.reCLM.contDiff.comp
      (f := fun X => F j (0, X) 0 0 + F j (0, X) 1 1) ?_
    have h : ∀ p q, ContDiff ℝ ∞ fun X => F j (0, X) p q := fun p q =>
      (contDiff_pi.1 (contDiff_pi.1 (hF j) p) q).comp (contDiff_const.prodMk contDiff_id)
    exact (h 0 0).add (h 1 1)
  have hHq : ∀ y : {x : SUTwoTuple κ // IsIrreducibleValues c x},
      H (entries y.1) = traceCoord (chartWords (n := n) (tupleClass c x₀)) (tupleClass c y) := by
    intro y
    refine PiLp.ext fun j => ?_
    change (F j (0, entries y.1) 0 0 + F j (0, entries y.1) 1 1).re =
      RepSpace.trace _ (RepSpace.mk (tupleRep c y))
    rw [hFw, hFw, repSpaceTrace_mk, ← hw j, tupleRep_lift, Matrix.trace_fin_two]
  have hind : IsInducing fun y : {x : SUTwoTuple κ // IsIrreducibleValues c x} => entries y.1 :=
    Canon.CassonHeegaard.isInducing_entries.comp IsInducing.subtypeVal
  obtain ⟨V, hV, hVeq⟩ := hind.isOpen_iff.1
    (e.open_source.preimage (continuous_tupleClass hc))
  refine ⟨V ∩ H ⁻¹' e.target, hV.inter (e.open_target.preimage hHs.continuous), ⟨?_, ?_⟩,
    fun X => e.symm (H X), ?_, ?_⟩
  · exact (Set.ext_iff.1 hVeq x₀).2 (mem_chart_source _ _)
  · rw [mem_preimage, hHq, ← chartAt_eq_traceCoord _ (mem_chart_source _ _)]
    exact e.map_source (mem_chart_source _ _)
  · exact (contMDiffOn_chart_symm (x := tupleClass c x₀)).comp hHs.contMDiff.contMDiffOn
      inter_subset_right
  · rintro y ⟨hy, -⟩
    have hys : tupleClass c y ∈ e.source := (Set.ext_iff.1 hVeq y).1 hy
    change e.symm (H (entries y.1)) = _
    rw [hHq, ← chartAt_eq_traceCoord _ hys]
    exact e.left_inv hys

/-- Near every class there is a section with smooth entries, through a given tuple of the
class. -/
theorem exists_section_tupleClass (hΓ : HasTangentCharts Γ n)
    (x₀ : {x : SUTwoTuple κ // IsIrreducibleValues c x}) :
    ∃ O : Set (irreducibleLocus Γ), IsOpen O ∧ tupleClass c x₀ ∈ O ∧
      ∃ S : irreducibleLocus Γ → κ → Fin 2 → Fin 2 → ℂ,
        ContMDiffOn (𝓡 n) 𝓘(ℝ, κ → Fin 2 → Fin 2 → ℂ) ∞ S O ∧
          S (tupleClass c x₀) = entries x₀.1 ∧
          ∀ d ∈ O, ∃ x : {x : SUTwoTuple κ // IsIrreducibleValues c x},
            tupleClass c x = d ∧ entries x.1 = S d := by
  have hmem : RepSpace.mk (tupleRep c x₀) ∈ irreducibleLocus Γ := (tupleClass c x₀).2
  obtain ⟨c₀, hc₀⟩ := hΓ.exists_chart _ hmem
  obtain ⟨t, -, hV, hσ, himage⟩ := c₀.exists_through hc₀
  have ht : RepSpace.mk (tupleRep c x₀) ∈ t.image := himage ▸ hc₀
  set y₀ := c₀.coord (RepSpace.mk (tupleRep c x₀))
  have hy₀ : y₀ ∈ t.V := hV ▸ c₀.coord_mem hc₀
  have hcoord : t.coord (RepSpace.mk (tupleRep c x₀)) = y₀ := by
    conv_lhs => rw [← hσ]
    exact t.coord_mk hy₀
  refine ⟨Subtype.val ⁻¹' t.image, t.isOpen_image.preimage continuous_subtype_val, ht,
    fun d => entries fun k => t.σ (t.coord d.1) (c k), ?_, ?_, fun d hd => ?_⟩
  · have hs : ContDiffOn ℝ ∞ (fun y => entries fun k => t.σ y (c k)) t.V :=
      contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun q =>
        t.contDiffOn (c k) p q
    exact hs.contMDiffOn.comp (contMDiff_traceCoord_locus (n := n) t.γ).contMDiffOn
      fun d hd => t.coord_mem hd
  · change (entries fun k => t.σ (t.coord (RepSpace.mk (tupleRep c x₀))) (c k)) = _
    rw [hcoord, hσ]
    exact congrArg entries (funext fun k => tupleRep_apply c x₀ k)
  · have hirr := t.isIrreducible _ (t.coord_mem hd)
    refine ⟨⟨fun k => t.σ (t.coord d.1) (c k), _, fun k => rfl, hirr⟩, ?_, rfl⟩
    rw [tupleClass_eq hc (mk_mem_irreducibleLocus_iff.2 hirr) _ fun k => rfl]
    exact Subtype.ext (t.mk_coord hd)

end General

/-- A representation with given values on generators is irreducible exactly when the tuple of
values is. -/
theorem isIrreducible_iff_isIrreducibleTuple {κ : Type*} {c : κ → Γ}
    (hc : Function.Surjective (FreeGroup.lift c))
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {x : SUTwoTuple κ} (hx : ∀ k, ρ (c k) = x k) :
    IsIrreducible ρ ↔ IsIrreducibleTuple x := by
  rw [Canon.CassonHeegaard.isIrreducibleTuple_iff_range]
  have h : ∀ w, ρ (FreeGroup.lift c w) = FreeGroup.lift x w := fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (ρ.comp (FreeGroup.lift c)) (FreeGroup.lift x)
      fun k => by simpa using hx k) w
  constructor
  · intro hρ
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 hρ
    obtain ⟨v, rfl⟩ := hc γ
    obtain ⟨w, rfl⟩ := hc δ
    exact ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, by rwa [← h, ← h]⟩
  · rintro ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, hne⟩
    exact (forall_invariant_iff_exists_not_commute ρ).2
      ⟨FreeGroup.lift c v, FreeGroup.lift c w, by rw [h, h]; exact hne⟩

/-! ### Free bases -/

/-- For a free basis the tuples of values of irreducible representations are the irreducible
tuples. -/
theorem isIrreducibleValues_freeGroupBasis_iff {κ : Type*} (b : FreeGroupBasis κ Γ)
    (x : SUTwoTuple κ) : IsIrreducibleValues b x ↔ IsIrreducibleTuple x := by
  have hc : Function.Surjective (FreeGroup.lift b) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure]
    exact closure_range_freeGroupBasis b
  refine ⟨fun ⟨ρ, hρ, hirr⟩ => (isIrreducible_iff_isIrreducibleTuple hc hρ).1 hirr,
    fun hx => ?_⟩
  have hρ : ∀ k, b.lift x (b k) = x k := fun k => by
    rw [FreeGroupBasis.lift_apply_apply, FreeGroupBasis.repr_apply_coe, FreeGroup.lift_apply_of]
  exact ⟨b.lift x, hρ, (isIrreducible_iff_isIrreducibleTuple hc hρ).2 hx⟩

/-! ### Surfaces -/

section Surface

variable {a b : Fin g → Γ}

/-- The letters of standard generators generate. -/
theorem surjective_lift_letters (hab : IsStandardGenerators a b) :
    Function.Surjective (FreeGroup.lift (letters a b)) := by
  intro γ
  obtain ⟨w, rfl⟩ := hab.1 γ
  refine ⟨FreeGroup.lift (Sum.elim (fun i => FreeGroup.of (i, 0))
    (fun i => FreeGroup.of (i, 1))) w, ?_⟩
  exact DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift (letters a b)).comp _)
    (FreeGroup.lift (Sum.elim a b)) (by rintro (i | i) <;> simp [letters])) w

/-- The product of the commutators of a tuple is the value of the product of commutators. -/
theorem relatorValue_eq_commutatorProd (x : SUTwoTuple (Fin g × Fin 2)) :
    Canon.CassonHeegaard.relatorValue x =
      FreeGroup.lift (Sum.elim (fun i => x (i, 0)) fun i => x (i, 1))
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) := by
  rw [lift_commutatorProd, SU2Rep.commutatorProd, prod_take_ofFn_self,
    Canon.CassonHeegaard.relatorValue, Canon.SurfaceWord.orientableWord, map_list_prod,
    List.map_ofFn]
  congr 2
  funext i
  simp [commutatorElement_def]

/-- For standard generators the tuples of values of irreducible representations are the
irreducible tuples that satisfy the relation. -/
theorem isIrreducibleValues_letters_iff (hab : IsStandardGenerators a b)
    (x : SUTwoTuple (Fin g × Fin 2)) :
    IsIrreducibleValues (letters a b) x ↔ x ∈ surfaceRepresentations g := by
  have hc := surjective_lift_letters hab
  constructor
  · rintro ⟨ρ, hρ, hirr⟩
    refine ⟨?_, (isIrreducible_iff_isIrreducibleTuple hc hρ).1 hirr⟩
    have h : FreeGroup.lift (Sum.elim (fun i => x (i, 0)) fun i => x (i, 1)) =
        ρ.comp (FreeGroup.lift (Sum.elim a b)) := by
      refine FreeGroup.ext_hom _ _ fun k => ?_
      rcases k with i | i <;> simp [← hρ, letters]
    rw [relatorValue_eq_commutatorProd, h, MonoidHom.comp_apply, hab.lift_relator, map_one]
  · rintro ⟨hR, hirr⟩
    rw [relatorValue_eq_commutatorProd] at hR
    obtain ⟨φ, hφ⟩ := hab.exists_hom _ hR
    have hval : ∀ k, φ (letters a b k) = x k := by
      rintro ⟨i, s⟩
      fin_cases s
      · simpa [letters] using hφ (FreeGroup.of (Sum.inl i))
      · simpa [letters] using hφ (FreeGroup.of (Sum.inr i))
    exact ⟨φ, hval, (isIrreducible_iff_isIrreducibleTuple hc hval).2 hirr⟩

/-- The class of a representation of the surface given by its tuple. -/
def surfaceClass (hab : IsStandardGenerators a b) (x : ↥(surfaceRepresentations g)) :
    irreducibleLocus Γ :=
  tupleClass (letters a b) ⟨x.1, (isIrreducibleValues_letters_iff hab x.1).2 x.2⟩

/-- The class of the values of a representation is its class. -/
theorem surfaceClass_eq (hab : IsStandardGenerators a b)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (x : ↥(surfaceRepresentations g)) (hx : ∀ k, ρ (letters a b k) = x.1 k) :
    surfaceClass hab x = ⟨RepSpace.mk ρ, hρ⟩ :=
  tupleClass_eq (surjective_lift_letters hab) hρ _ hx

/-- **The class map of a surface.**  The class of a tuple is a class map of the representations of
the surface. -/
theorem isClassMap_surfaceClass (hab : IsStandardGenerators a b)
    [HasTraceCharts Γ (6 * g - 6)] :
    HeegaardLift.IsClassMap (6 * g - 6) (surfaceClass hab) where
  eq_iff x y := tupleClass_eq_iff (surjective_lift_letters hab) _ _
  exists_extension x := by
    obtain ⟨O, hO, hx, Q, hQ, hQq⟩ := exists_extension_tupleClass (n := 6 * g - 6)
      (surjective_lift_letters hab)
      ⟨x.1, (isIrreducibleValues_letters_iff hab x.1).2 x.2⟩
    exact ⟨O, hO, hx, Q, hQ, fun y hy => hQq ⟨y.1, _⟩ hy⟩
  exists_section ξ := by
    obtain ⟨ξ, ρ, rfl, hρ⟩ := ξ
    obtain ⟨O, hO, hcO, S, hS, -, hSq⟩ := exists_section_tupleClass
      (surjective_lift_letters hab) hab.hasTangentCharts
      ⟨fun k => ρ (letters a b k), ρ, fun _ => rfl, hρ⟩
    rw [tupleClass_eq (surjective_lift_letters hab)
      (mk_mem_irreducibleLocus_iff.2 hρ) _ fun _ => rfl] at hcO
    refine ⟨O, hO, hcO, S, hS, fun d hd => ?_⟩
    obtain ⟨z, hz, hzS⟩ := hSq d hd
    exact ⟨⟨z.1, (isIrreducibleValues_letters_iff hab z.1).1 z.2⟩, hz, hzS⟩

end Surface

end Casson.HeegaardLocus

end
