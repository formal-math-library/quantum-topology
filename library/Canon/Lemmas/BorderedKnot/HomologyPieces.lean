/-
The bidegrees of the variables on homology, and adjoining an acyclic pair.
-/
import Canon.BorderedKnot.UVComplex
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pieces of the homology and adjoining an acyclic pair

`U` moves the pieces of the homology by `(-2, -1)` and `V` by `(0, 1)`.  A complex with a
retraction onto another up to a homogeneous homotopy has the same bigraded homology; adjoining
two generators joined by an arrow with coefficient one is such a case.

## Main definitions

* `BorderedKnot.BigradedUVComplex.adjoinPair`: the complex with two generators more.

## Main results

* `BorderedKnot.BigradedUVComplex.U_smul_mem_homologyPiece`,
  `BorderedKnot.BigradedUVComplex.V_smul_mem_homologyPiece`
* `BorderedKnot.BigradedUVComplex.IsHomologyIso.symm`,
  `BorderedKnot.BigradedUVComplex.IsHomologyIso.trans`
* `BorderedKnot.BigradedUVComplex.exists_isHomologyIso_adjoinPair`
-/

namespace BorderedKnot

namespace BigradedUVComplex

set_option maxSynthPendingDepth 3

variable (C : BigradedUVComplex)

/-- Multiplying by a monomial moves the bidegree by that of the monomial. -/
theorem monomial_smul_mem_piece (a b : ℕ) {d : ℤ} {s : ℚ} {v : C.Gen →₀ UVRing}
    (hv : v ∈ C.piece d s) :
    (UVRing.U ^ a * UVRing.V ^ b) • v ∈ C.piece (d - 2 * a) (s - a + b) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g, a', b', hd, hs, rfl⟩ := hw
    refine Submodule.subset_span ⟨g, a' + a, b' + b, by push_cast; omega,
      by push_cast; linarith, ?_⟩
    rw [Finsupp.smul_single, smul_eq_mul]
    congr 1
    ring
  | zero => simp
  | add u w _ _ hu hw => rw [smul_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ r hu

/-- `U` lowers the bidegree of a homology class by `(2, 1)`. -/
theorem U_smul_mem_homologyPiece {d : ℤ} {s : ℚ} {x : C.homology}
    (hx : x ∈ C.homologyPiece d s) : UVRing.U • x ∈ C.homologyPiece (d - 2) (s - 1) := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨UVRing.U • z, ?_, rfl⟩
  simpa using C.monomial_smul_mem_piece 1 0 hz

/-- `V` raises the bidegree of a homology class by `(0, 1)`. -/
theorem V_smul_mem_homologyPiece {d : ℤ} {s : ℚ} {x : C.homology}
    (hx : x ∈ C.homologyPiece d s) : UVRing.V • x ∈ C.homologyPiece d (s + 1) := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨UVRing.V • z, ?_, rfl⟩
  simpa using C.monomial_smul_mem_piece 0 1 hz

variable {C}

/-- The inverse of an isomorphism of bigraded homologies is one. -/
theorem IsHomologyIso.symm {C' : BigradedUVComplex} {e : C.homology ≃ₗ[UVRing] C'.homology}
    (he : IsHomologyIso e) : IsHomologyIso e.symm := fun d s => by
  rw [← he d s, Set.image_image]
  simp

/-- A composite of isomorphisms of bigraded homologies is one. -/
theorem IsHomologyIso.trans {C' C'' : BigradedUVComplex}
    {e : C.homology ≃ₗ[UVRing] C'.homology} {e' : C'.homology ≃ₗ[UVRing] C''.homology}
    (he : IsHomologyIso e) (he' : IsHomologyIso e') : IsHomologyIso (e.trans e') := fun d s => by
  rw [← he' d s, ← he d s, Set.image_image]
  rfl

/-- Maps of complexes of bidegree `(0, 0)` with `π ∘ ι = 1`, and `ι ∘ π` homotopic to the
identity, give an isomorphism of the bigraded homologies. -/
theorem exists_isHomologyIso_of_retraction {C' : BigradedUVComplex}
    (ι : (C.Gen →₀ UVRing) →ₗ[UVRing] C'.Gen →₀ UVRing)
    (π : (C'.Gen →₀ UVRing) →ₗ[UVRing] C.Gen →₀ UVRing)
    (h : (C'.Gen →₀ UVRing) →ₗ[UVRing] C'.Gen →₀ UVRing)
    (hι : ∀ v, C'.differential (ι v) = ι (C.differential v))
    (hπ : ∀ v, C.differential (π v) = π (C'.differential v)) (hπι : ∀ v, π (ι v) = v)
    (hh : ∀ v, ι (π v) - v = C'.differential (h v) + h (C'.differential v))
    (hιp : ∀ d s, ∀ v ∈ C.piece d s, ι v ∈ C'.piece d s)
    (hπp : ∀ d s, ∀ v ∈ C'.piece d s, π v ∈ C.piece d s) :
    ∃ e : C.homology ≃ₗ[UVRing] C'.homology, IsHomologyIso e := by
  have hcyc : ∀ z : LinearMap.ker C.differential, ι z ∈ LinearMap.ker C'.differential := fun z => by
    rw [LinearMap.mem_ker, hι, LinearMap.mem_ker.1 z.2, map_zero]
  have hcyc' : ∀ z : LinearMap.ker C'.differential, π z ∈ LinearMap.ker C.differential :=
      fun z => by
    rw [LinearMap.mem_ker, hπ, LinearMap.mem_ker.1 z.2, map_zero]
  let F : C.homology →ₗ[UVRing] C'.homology :=
    Submodule.mapQ _ _ ((ι.domRestrict _).codRestrict _ hcyc) (by
      rintro z ⟨w, hw⟩
      exact ⟨ι w, by rw [hι, hw]; rfl⟩)
  let G : C'.homology →ₗ[UVRing] C.homology :=
    Submodule.mapQ _ _ ((π.domRestrict _).codRestrict _ hcyc') (by
      rintro z ⟨w, hw⟩
      exact ⟨π w, by rw [hπ, hw]; rfl⟩)
  have h1 : G ∘ₗ F = LinearMap.id := Submodule.linearMap_qext _ (LinearMap.ext fun z => by
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hπι z.1)))
  have h2 : F ∘ₗ G = LinearMap.id := Submodule.linearMap_qext _ (LinearMap.ext fun z => by
    refine (Submodule.Quotient.eq _).2 ⟨h z, ?_⟩
    change C'.differential (h z) = ι (π z) - (z : C'.Gen →₀ UVRing)
    rw [hh, LinearMap.mem_ker.1 z.2, map_zero, add_zero])
  refine ⟨LinearEquiv.ofLinearMap F G h2 h1, fun d s => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨⟨ι z, hcyc z⟩, hιp d s _ hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨G (Submodule.Quotient.mk z), ⟨⟨π z, hcyc' z⟩, hπp d s _ hz, rfl⟩,
      LinearMap.congr_fun h2 (Submodule.Quotient.mk z)⟩

variable (C)

/-- The complex with two generators more, of bidegrees `(d + 1, s)` and `(d, s)`, the first
mapped to the second. -/
noncomputable def adjoinPair (d : ℤ) (s : ℚ) : BigradedUVComplex where
  Gen := C.Gen ⊕ Bool
  fintype := inferInstance
  maslov := Sum.elim C.maslov fun b => if b then d + 1 else d
  alexander := Sum.elim C.alexander fun _ => s
  differential := Finsupp.linearCombination UVRing (Sum.elim
    (fun g => (C.differential (Finsupp.single g 1)).mapDomain Sum.inl)
    fun b => if b then Finsupp.single (Sum.inr false) 1 else 0)

/-- Adjoining a pair joined by an arrow with coefficient one keeps the bigraded homology. -/
theorem exists_isHomologyIso_adjoinPair (d : ℤ) (s : ℚ) :
    ∃ e : C.homology ≃ₗ[UVRing] (C.adjoinPair d s).homology, IsHomologyIso e := by
  let ι : (C.Gen →₀ UVRing) →ₗ[UVRing] C.Gen ⊕ Bool →₀ UVRing :=
    Finsupp.lmapDomain UVRing UVRing Sum.inl
  let π : (C.Gen ⊕ Bool →₀ UVRing) →ₗ[UVRing] C.Gen →₀ UVRing :=
    Finsupp.linearCombination UVRing (Sum.elim (fun g => Finsupp.single g 1) fun _ => 0)
  let h : (C.Gen ⊕ Bool →₀ UVRing) →ₗ[UVRing] C.Gen ⊕ Bool →₀ UVRing :=
    Finsupp.linearCombination UVRing (Sum.elim (fun _ => 0)
      fun b => if b then 0 else -Finsupp.single (Sum.inr true) 1)
  let D : (C.Gen ⊕ Bool →₀ UVRing) →ₗ[UVRing] C.Gen ⊕ Bool →₀ UVRing :=
    (C.adjoinPair d s).differential
  have hd : ∀ (g : C.Gen ⊕ Bool) (c : UVRing), D (Finsupp.single g c) = c • Sum.elim
      (fun g => ι (C.differential (Finsupp.single g 1)))
      (fun b => if b then Finsupp.single (Sum.inr false) 1 else 0) g := fun g c =>
    Finsupp.linearCombination_single _ _ _
  have hCsmul : ∀ (g : C.Gen) (c : UVRing),
      C.differential (Finsupp.single g c) = c • C.differential (Finsupp.single g 1) := fun g c => by
    rw [← map_smul, Finsupp.smul_single_one]
  have hπι : ∀ v, π (ι v) = v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single g c => simp [π, ι, Finsupp.mapDomain_single]
  have hhι : ∀ v, h (ι v) = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw, add_zero]
    | single g c => simp [h, ι, Finsupp.mapDomain_single]
  have hDι : ∀ v, D (ι v) = ι (C.differential v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single g c =>
      rw [show ι (Finsupp.single g c) = Finsupp.single (Sum.inl g) c from
        Finsupp.mapDomain_single, hd, hCsmul, map_smul, Sum.elim_inl]
  have hDπ : ∀ v, C.differential (π v) = π (D v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single g c =>
      rw [hd, map_smul]
      rcases g with g | _ | _
      · rw [Sum.elim_inl, hπι, ← hCsmul]
        simp [π]
      all_goals simp [π]
  have hDh : ∀ v, ι (π v) - v = D (h v) + h (D v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw =>
      simp only [map_add]
      rw [add_sub_add_comm, hu, hw]
      abel
    | single g c =>
      rw [hd, map_smul]
      rcases g with g | _ | _
      · rw [Sum.elim_inl, hhι]
        simp [ι, π, h, Finsupp.mapDomain_single]
      · simp [π, h, hd]
      · simp [π, h]
  let M : C.Gen ⊕ Bool → ℤ := Sum.elim C.maslov fun b => if b then d + 1 else d
  let A : C.Gen ⊕ Bool → ℚ := Sum.elim C.alexander fun _ => s
  have hιp : ∀ a b, ∀ v ∈ C.piece a b, ι v ∈ uvPiece M A a b := fun a b v hv => by
    refine (Submodule.span_le (p := (uvPiece M A a b).comap (ι.restrictScalars (ZMod 2)))).2 ?_ hv
    rintro _ ⟨g, i, j, hM, hA, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl g, i, j, hM, hA, Finsupp.mapDomain_single⟩
  have hπp : ∀ a b, ∀ v ∈ uvPiece M A a b, π v ∈ C.piece a b := fun a b v hv => by
    refine (Submodule.span_le (p := (C.piece a b).comap (π.restrictScalars (ZMod 2)))).2 ?_ hv
    rintro _ ⟨g, i, j, hM, hA, rfl⟩
    rcases g with g | _
    · exact Submodule.subset_span ⟨g, i, j, hM, hA, by simp [π]⟩
    · simp [π]
  exact exists_isHomologyIso_of_retraction (C' := C.adjoinPair d s) ι π h hDι hDπ hπι hDh hιp hπp

end BigradedUVComplex

end BorderedKnot
