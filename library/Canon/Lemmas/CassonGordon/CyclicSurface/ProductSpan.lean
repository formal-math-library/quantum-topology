/-
The second cohomology of the square of the triangulated Fermat surface.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.FundamentalClass
import Canon.Lemmas.Duality.CupPairingInvariance

/-!
# The second cohomology of the square of the Fermat surface

Over the cover of the first factor by stars a class is measured by its restriction to a slice, by
classes of degree one on the edges and by numbers on the triangles.  Hence the classes of degree
two are combinations of the two pull-backs of the top class and of products of classes of degree
one of the two factors.

## Main results

* `Knot.CassonGordon.CyclicSurface.crossClass`: the product of classes of the two factors.
* `Knot.CassonGordon.CyclicSurface.exists_eq_combination`: the spanning family.
-/

open Set Function AlgebraicTopology

noncomputable section

namespace Knot.CassonGordon.CyclicSurface

variable {N : ℕ} [NeZero N]

/-- The product of two classes of degree one of the factors. -/
def crossClass :
    singularCohomologyB ℚ (CyclicSurface N) ℚ 1 →ₗ[ℚ]
      singularCohomologyB ℚ (CyclicSurface N) ℚ 1 →ₗ[ℚ]
        singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2 :=
  (cupProductB (LinearMap.mul ℚ ℚ) (p := 1) (q := 1)).compl₁₂
    (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.fst)
    (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.snd)

/-- The class of a rational cocycle, linearly. -/
def classHom {X : Type} [TopologicalSpace X] (k : ℕ) :
    singularCocyclesB ℚ X ℚ k →ₗ[ℚ] singularCohomologyB ℚ X ℚ k :=
  Submodule.mkQ _

omit [NeZero N] in
/-- A slice composed with the second projection is the identity. -/
theorem snd_comp_slice (p : CyclicSurface N) :
    ContinuousMap.snd.comp (slice (Y := CyclicSurface N) p) = ContinuousMap.id _ :=
  rfl

omit [NeZero N] in
/-- A cochain of degree zero of the first factor is constant on a slice. -/
theorem map_slice_map_fst {Y : Type} [TopologicalSpace Y] (p : CyclicSurface N)
    (g : singularCochain (CyclicSurface N) ℚ 0) :
    singularCochainMap ℚ ℚ 0 (slice (Y := Y) p)
      (singularCochainMap ℚ ℚ 0 ContinuousMap.fst g) = fun _ =>
        g (SingularSimplex.vertexAt p) := by
  funext τ
  rw [singularCochainMap_apply, singularCochainMap_apply]
  exact congrArg g (SingularSimplex.ext_toMap fun z => by
    rw [toMap_singularSimplexMap, toMap_singularSimplexMap, SingularSimplex.vertexAt,
      SingularSimplex.toMap_ofMap]
    rfl)

omit [NeZero N] in
/-- A cochain on a slice inside a set where it vanishes is zero. -/
theorem map_slice_eq_zero {Y : Type} [TopologicalSpace Y] {k : ℕ} {S : Set (CyclicSurface N)}
    {g : singularCochain (CyclicSurface N × Y) ℚ k} (hg : IsVanishingOn g (Prod.fst ⁻¹' S))
    {p : CyclicSurface N} (hp : p ∈ S) :
    singularCochainMap ℚ ℚ k (slice p) g = 0 := by
  refine isVanishingOn_univ_iff.1 ((hg.singularCochainMap ℚ (slice p)).mono fun y _ => ?_)
  exact hp

variable [Fact (1 < N)]

/-- A class minus a multiple of the top class of the second factor is exact on every slice. -/
theorem exists_exact_on_slices
    (φ₀ : singularCocyclesB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2) :
    ∃ (b : ℚ) (φ : singularCocyclesB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2),
      classHom 2 φ =
        classHom 2 φ₀ -
          b • singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd topClass ∧
      ∀ p : CyclicSurface N, ∃ e,
        singularCochainMap ℚ ℚ 2 (slice p) φ.1 = singularCoboundary ℚ _ ℚ 1 e := by
  let P := CyclicSurface N × CyclicSurface N
  let cls : singularCocyclesB ℚ P ℚ 2 →ₗ[ℚ] singularCohomologyB ℚ P ℚ 2 := classHom 2
  obtain ⟨w, hw⟩ := singularCohomologyB.exists_mk_eq (topClass (N := N))
  obtain ⟨p₀⟩ := (instPathConnectedSpace (N := N)).nonempty
  set b := totalDegree (singularCohomologyB.map ℚ ℚ 2 (slice p₀) (cls φ₀)) with hb
  set φ : singularCocyclesB ℚ P ℚ 2 :=
    φ₀ - b • singularCocycleMap ℚ ℚ 2 ContinuousMap.snd w with hφdef
  have hslice : ∀ p : CyclicSurface N, ∃ e,
      singularCochainMap ℚ ℚ 2 (slice p) φ.1 = singularCoboundary ℚ _ ℚ 1 e := fun p => by
    have hhom : ContinuousMap.Homotopic (slice (Y := CyclicSurface N) p) (slice p₀) := by
      let γ := PathConnectedSpace.somePath p p₀
      exact ⟨{ toFun := fun s => (γ s.1, s.2)
               continuous_toFun := by fun_prop
               map_zero_left := fun y => by simp
               map_one_left := fun y => by simp }⟩
    have hzero : singularCohomologyB.map ℚ ℚ 2 (slice p) (cls φ) = 0 := by
      rw [singularCohomologyB.map_eq_of_homotopic ℚ ℚ 2 hhom, hφdef]
      refine eq_zero_of_totalDegree ?_
      rw [map_sub, map_smul, map_sub, map_smul, map_sub, map_smul,
        show cls (singularCocycleMap ℚ ℚ 2 ContinuousMap.snd w) =
          singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd topClass by rw [← hw]; rfl,
        ← LinearMap.comp_apply (singularCohomologyB.map ℚ ℚ 2 (slice p₀))
          (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd),
        ← singularCohomologyB.map_comp, snd_comp_slice, singularCohomologyB.map_id,
        LinearMap.id_apply, totalDegree_topClass, show totalDegree
          (singularCohomologyB.map ℚ ℚ 2 (slice p₀) (cls φ₀)) = b from rfl, smul_eq_mul, mul_one,
        sub_self]
    change singularCohomologyB.map ℚ ℚ 2 (slice p)
      (Submodule.Quotient.mk φ : singularCohomologyB ℚ P ℚ 2) = 0 at hzero
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      mem_singularCoboundaries_succ_iff] at hzero
    obtain ⟨e, he⟩ := hzero
    exact ⟨e, he.symm⟩
  refine ⟨b, φ, ?_, hslice⟩
  show cls φ = cls φ₀ - b • _
  rw [hφdef, map_sub, map_smul, ← hw]
  rfl

omit [Fact (1 < N)] in
/-- A cocycle exact on the slices has primitives over the colours. -/
theorem exists_primitive_colours
    {φ : singularCocyclesB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2}
    (hslice : ∀ p : CyclicSurface N, ∃ e,
      singularCochainMap ℚ ℚ 2 (slice p) φ.1 = singularCoboundary ℚ _ ℚ 1 e) :
    ∃ f : Fin 3 → singularCochain (CyclicSurface N × CyclicSurface N) ℚ 1, ∀ k,
      IsVanishingOn (φ.1 - singularCoboundary ℚ _ ℚ 1 (f k)) (Prod.fst ⁻¹' colourSet k) := by
  let P := CyclicSurface N × CyclicSurface N
  have hd : ∀ S, IsVanishingOn (singularCoboundary ℚ P ℚ 2 φ.1) S := fun S =>
    (mem_singularCocycles_iff.1 φ.2).symm ▸ isVanishingOn_zero _ _
  have hf : ∀ k, ∃ f, IsVanishingOn (φ.1 - singularCoboundary ℚ P ℚ 1 f)
      (Prod.fst ⁻¹' colourSet k) := fun k => by
    rw [colourSet, preimage_iUnion]
    refine exists_primitive_iUnion (fun x => (isOpen_star k x).preimage continuous_fst)
      (fun _ _ h => (disjoint_star k h).preimage _) (hd _) fun x => ?_
    obtain ⟨t, ht⟩ := exists_star_eq_face k x
    rw [ht]
    obtain ⟨e, he⟩ := hslice (faceCentre {k} (Finset.singleton_nonempty k) t)
    exact exists_primitive_prod_face _ (Finset.singleton_nonempty k) t (hd _) he
  choose f hf using hf
  exact ⟨f, hf⟩

/-- The centre of the star of an edge. -/
def edgeCentre (k : Fin 3) (q : ZMod N × ZMod N) : CyclicSurface N :=
  faceCentre {fstColour k, sndColour k} (Finset.insert_nonempty _ _)
    (exists_vertex_eq k q).choose

omit [Fact (1 < N)] [NeZero N] in
/-- The centre lies in the star of its edge. -/
theorem edgeCentre_mem (k : Fin 3) (q : ZMod N × ZMod N) : edgeCentre k q ∈ edgeStar k q := by
  rw [edgeStar_eq_face (exists_vertex_eq k q).choose_spec.1 (exists_vertex_eq k q).choose_spec.2]
  exact faceCentre_mem _ _ _

omit [Fact (1 < N)] in
/-- The classes on the slices over the edges add up on the triangles. -/
theorem exists_edgeClasses {φ : singularCocyclesB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2}
    {f : Fin 3 → singularCochain (CyclicSurface N × CyclicSurface N) ℚ 1} (hf : ∀ k,
      IsVanishingOn (φ.1 - singularCoboundary ℚ _ ℚ 1 (f k)) (Prod.fst ⁻¹' colourSet k)) :
    ∃ L : Fin 3 → ZMod N × ZMod N → singularCohomologyB ℚ (CyclicSurface N) ℚ 1,
      (∀ s : Triangle N, L 0 (s.vertex 0, s.vertex 1) + L 1 (s.vertex 1, s.vertex 2) =
        L 2 (s.vertex 0, s.vertex 2)) ∧
      ∀ k q, ∃ h : singularCochainMap ℚ ℚ 1 (slice (edgeCentre k q))
          (f (fstColour k) - f (sndColour k)) ∈ singularCocyclesB ℚ (CyclicSurface N) ℚ 1,
        classHom 1 ⟨_, h⟩ = L k q := by
  let P := CyclicSurface N × CyclicSurface N
  let g : Fin 3 → singularCochain P ℚ 1 := fun k => f (fstColour k) - f (sndColour k)
  have hg : ∀ k, IsVanishingOn (singularCoboundary ℚ P ℚ 1 (g k))
      (Prod.fst ⁻¹' edgeSet k) := fun k => by
    simp only [g, map_sub]
    simpa [edgeSet] using ((hf (sndColour k)).mono (preimage_mono inter_subset_right)).sub
      ((hf (fstColour k)).mono (preimage_mono inter_subset_left))
  have hgq : ∀ k q, IsVanishingOn (singularCoboundary ℚ P ℚ 1 (g k))
      (Prod.fst ⁻¹' edgeStar k q) := fun k q =>
    (hg k).mono (preimage_mono (edgeSet_eq (N := N) k ▸ subset_iUnion _ q))
  -- the classes on the edges
  let m : Fin 3 → ZMod N × ZMod N → CyclicSurface N := edgeCentre
  have hm : ∀ k q, m k q ∈ edgeStar k q := edgeCentre_mem
  have hl : ∀ k q, singularCochainMap ℚ ℚ 1 (slice (m k q)) (g k) ∈
      singularCocyclesB ℚ (CyclicSurface N) ℚ 1 := fun k q => by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary]
    exact map_slice_eq_zero (hgq k q) (hm k q)
  let L : Fin 3 → ZMod N × ZMod N → singularCohomologyB ℚ (CyclicSurface N) ℚ 1 := fun k q =>
    Submodule.Quotient.mk ⟨_, hl k q⟩
  have hLp : ∀ k q p, p ∈ edgeStar k q → ∃ h : singularCochainMap ℚ ℚ 1 (slice p) (g k) ∈
      singularCocyclesB ℚ (CyclicSurface N) ℚ 1,
      (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℚ (CyclicSurface N) ℚ 1) = L k q := by
    intro k q p hp
    set ℓ := singularCochainMap ℚ ℚ 1 (slice (m k q)) (g k)
    have hc : IsVanishingOn (singularCoboundary ℚ P ℚ 1
        (g k - singularCochainMap ℚ ℚ 1 ContinuousMap.snd ℓ))
        (Prod.fst ⁻¹' edgeStar k q) := by
      rw [map_sub, ← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 (hl k q),
        map_zero, sub_zero]
      exact hgq k q
    have hb0 : singularCochainMap ℚ ℚ 1 (slice (m k q))
        (g k - singularCochainMap ℚ ℚ 1 ContinuousMap.snd ℓ) =
          singularCoboundary ℚ (CyclicSurface N) ℚ 0 0 := by
      rw [map_zero, map_sub, ← LinearMap.comp_apply (singularCochainMap ℚ ℚ 1 (slice (m k q))),
        ← singularCochainMap_comp, snd_comp_slice, singularCochainMap_id, LinearMap.id_apply,
        sub_self]
    obtain ⟨c, hc'⟩ : ∃ c, IsVanishingOn (g k - singularCochainMap ℚ ℚ 1 ContinuousMap.snd ℓ -
        singularCoboundary ℚ P ℚ 0 c) (Prod.fst ⁻¹' edgeStar k q) := by
      rw [edgeStar_eq_face (exists_vertex_eq k q).choose_spec.1
        (exists_vertex_eq k q).choose_spec.2] at hc ⊢
      exact exists_primitive_prod_face _ _ (exists_vertex_eq k q).choose hc hb0
    have h0 := map_slice_eq_zero hc' hp
    rw [map_sub, map_sub, ← LinearMap.comp_apply (singularCochainMap ℚ ℚ 1 (slice p)),
      ← singularCochainMap_comp, snd_comp_slice, singularCochainMap_id, LinearMap.id_apply,
      singularCochainMap_singularCoboundary, sub_eq_zero] at h0
    refine ⟨?_, singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2
      ⟨_, h0.symm⟩)⟩
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary]
    exact map_slice_eq_zero (hgq k q) hp
  have hLadd : ∀ s : Triangle N, L 0 (s.vertex 0, s.vertex 1) + L 1 (s.vertex 1, s.vertex 2) =
      L 2 (s.vertex 0, s.vertex 2) := fun s => by
    have hc := faceCentre_mem Finset.univ Finset.univ_nonempty s
    set p := faceCentre Finset.univ Finset.univ_nonempty s
    have hmem := mem_edgeStar_of_mem_triangleStar hc
    obtain ⟨h0, e0⟩ := hLp 0 (s.vertex 0, s.vertex 1) p (hmem 0)
    obtain ⟨h1, e1⟩ := hLp 1 (s.vertex 1, s.vertex 2) p (hmem 1)
    obtain ⟨h2, e2⟩ := hLp 2 (s.vertex 0, s.vertex 2) p (hmem 2)
    rw [← e0, ← e1, ← e2, ← singularCohomologyB.mk_add]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    rw [Submodule.coe_add, ← map_add]
    simp [g, fstColour, sndColour]
  exact ⟨L, hLadd, fun k q => ⟨hl k q, rfl⟩⟩

/-- Subtracting products leaves exact differences over the edges. -/
theorem exists_subtract_products
    {φ : singularCocyclesB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2}
    {f : Fin 3 → singularCochain (CyclicSurface N × CyclicSurface N) ℚ 1} (hf : ∀ k,
      IsVanishingOn (φ.1 - singularCoboundary ℚ _ ℚ 1 (f k)) (Prod.fst ⁻¹' colourSet k)) :
    ∃ (x : ZMod N × ZMod N → singularCohomologyB ℚ (CyclicSurface N) ℚ 1)
      (ψ : singularCocyclesB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2)
      (f' : Fin 3 → singularCochain (CyclicSurface N × CyclicSurface N) ℚ 1)
      (h : Fin 3 → singularCochain (CyclicSurface N × CyclicSurface N) ℚ 0),
      classHom 2 ψ =
        ∑ u, crossClass (x u) (classOf (Pi.single u 1)) ∧
      (∀ k, IsVanishingOn ((φ - ψ).1 - singularCoboundary ℚ _ ℚ 1 (f' k))
        (Prod.fst ⁻¹' colourSet k)) ∧
      ∀ k, IsVanishingOn (f' (fstColour k) - f' (sndColour k) - singularCoboundary ℚ _ ℚ 0 (h k))
        (Prod.fst ⁻¹' edgeSet k) := by
  let P := CyclicSurface N × CyclicSurface N
  obtain ⟨L, hLadd, hLk⟩ := exists_edgeClasses hf
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (classOf (N := N))
    (LinearMap.range_eq_top.2 surjective_classOf)
  have hcoord : ∀ l, ∑ u, R l u • classOf (Pi.single u 1) = l := fun l => by
    have := LinearMap.congr_fun hR l
    rw [LinearMap.comp_apply, pi_eq_sum_univ' (R l), map_sum] at this
    simpa using this
  let g : Fin 3 → singularCochain P ℚ 1 := fun k => f (fstColour k) - f (sndColour k)
  let m : Fin 3 → ZMod N × ZMod N → CyclicSurface N := edgeCentre
  have hm : ∀ k q, m k q ∈ edgeStar k q := edgeCentre_mem
  choose hl hLeq using hLk
  let e : ZMod N × ZMod N → EdgeData N := fun u k a c => R (L k (a, c)) u
  have he : ∀ u, IsEdgeCocycle (e u) := fun u s => by
    have := congrArg (fun l => R l u) (hLadd s)
    simpa [e] using this
  choose x hx using fun u => exists_class (he u)
  choose φx fx hxeq hxf hxg using hx
  choose wu hwu using fun u : ZMod N × ZMod N =>
    singularCohomologyB.exists_mk_eq (classOf (Pi.single u (1 : ℚ)))
  let F : Fin 3 → singularCochain P ℚ 1 := fun k => ∑ u, cochainCupAux (LinearMap.mul ℚ ℚ) 0 1 1
    (singularCochainMap ℚ ℚ 0 ContinuousMap.fst (fx u k))
    (singularCochainMap ℚ ℚ 1 ContinuousMap.snd (wu u).1)
  let ψ : singularCocyclesB ℚ P ℚ 2 := ∑ u, ⟨cochainCup (LinearMap.mul ℚ ℚ) 1 1
    (singularCocycleMap ℚ ℚ 1 ContinuousMap.fst (φx u)).1
    (singularCocycleMap ℚ ℚ 1 ContinuousMap.snd (wu u)).1,
    cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ)
      (singularCocycleMap ℚ ℚ 1 ContinuousMap.fst (φx u)).2
      (singularCocycleMap ℚ ℚ 1 ContinuousMap.snd (wu u)).2⟩
  let f' : Fin 3 → singularCochain P ℚ 1 := fun k => f k - F k
  have hf' : ∀ k, IsVanishingOn ((φ - ψ).1 - singularCoboundary ℚ P ℚ 1 (f' k))
      (Prod.fst ⁻¹' colourSet k) := fun k => by
    have hu : ∀ u, IsVanishingOn (cochainCup (LinearMap.mul ℚ ℚ) 1 1
        (singularCocycleMap ℚ ℚ 1 ContinuousMap.fst (φx u)).1
        (singularCocycleMap ℚ ℚ 1 ContinuousMap.snd (wu u)).1 -
          singularCoboundary ℚ P ℚ 1 (cochainCupAux (LinearMap.mul ℚ ℚ) 0 1 1
            (singularCochainMap ℚ ℚ 0 ContinuousMap.fst (fx u k))
            (singularCochainMap ℚ ℚ 1 ContinuousMap.snd (wu u).1)))
        (Prod.fst ⁻¹' colourSet k) := fun u => by
      have hleib := singularCoboundary_cochainCupAux (R := ℚ) (X := P) (LinearMap.mul ℚ ℚ) 0 1
        (singularCochainMap ℚ ℚ 0 ContinuousMap.fst (fx u k))
        (singularCochainMap ℚ ℚ 1 ContinuousMap.snd (wu u).1)
      rw [← singularCochainMap_singularCoboundary, ← singularCochainMap_singularCoboundary,
        mem_singularCocycles_iff.1 (wu u).2, map_zero, map_zero, smul_zero, add_zero] at hleib
      have h := ((hxf u k).singularCochainMap ℚ ContinuousMap.fst).cochainCupAux_left
        (LinearMap.mul ℚ ℚ) 1 2 (singularCochainMap ℚ ℚ 1 ContinuousMap.snd (wu u).1)
      rw [map_sub, LinearMap.map_sub₂] at h
      show IsVanishingOn (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 _ _ -
        singularCoboundary ℚ P ℚ (0 + 1) _) _
      rw [hleib]
      exact h
    have hsum : IsVanishingOn (ψ.1 - singularCoboundary ℚ P ℚ 1 (F k))
        (Prod.fst ⁻¹' colourSet k) := fun σ hσ => by
      simp only [ψ, F, map_sum, Submodule.coe_sum, ← Finset.sum_sub_distrib, Finset.sum_apply]
      exact Finset.sum_eq_zero fun u _ => hu u σ hσ
    have := (hf k).sub hsum
    rw [Submodule.coe_sub, map_sub]
    convert this using 1
    abel
  let g' : Fin 3 → singularCochain P ℚ 1 := fun k => f' (fstColour k) - f' (sndColour k)
  have hg' : ∀ k, IsVanishingOn (singularCoboundary ℚ P ℚ 1 (g' k))
      (Prod.fst ⁻¹' edgeSet k) := fun k => by
    simp only [g', map_sub]
    simpa [edgeSet] using ((hf' (sndColour k)).mono (preimage_mono inter_subset_right)).sub
      ((hf' (fstColour k)).mono (preimage_mono inter_subset_left))
  have hh : ∀ k, ∃ h, IsVanishingOn (g' k - singularCoboundary ℚ P ℚ 0 h)
      (Prod.fst ⁻¹' edgeSet k) := fun k => by
    have hcl := hg' k
    rw [edgeSet_eq, preimage_iUnion] at hcl ⊢
    refine exists_primitive_iUnion (fun q => (isOpen_edgeStar k q).preimage continuous_fst)
      (fun _ _ h => (pairwise_disjoint_edgeStar k h).preimage _) hcl fun q => ?_
    -- the slice over the centre
    have hval : singularCochainMap ℚ ℚ 1 (slice (m k q)) (g' k) =
        singularCochainMap ℚ ℚ 1 (slice (m k q)) (g k) - ∑ u, e u k q.1 q.2 • (wu u).1 := by
      have hF : ∀ j u, singularCochainMap ℚ ℚ 1 (slice (m k q))
          (cochainCupAux (LinearMap.mul ℚ ℚ) 0 1 1
            (singularCochainMap ℚ ℚ 0 ContinuousMap.fst (fx u j))
            (singularCochainMap ℚ ℚ 1 ContinuousMap.snd (wu u).1)) =
          fx u j (SingularSimplex.vertexAt (m k q)) • (wu u).1 := fun j u => by
        rw [singularCochainMap_cochainCupAux, map_slice_map_fst,
          ← LinearMap.comp_apply (singularCochainMap ℚ ℚ 1 (slice (m k q))),
          ← singularCochainMap_comp, snd_comp_slice, singularCochainMap_id, LinearMap.id_apply]
        funext σ
        have h := isVanishingOn_cochainCupAux_const (X := CyclicSurface N) (LinearMap.mul ℚ ℚ) 1
          (fx u j (SingularSimplex.vertexAt (m k q))) (S := univ)
          (φ := fun _ => fx u j (SingularSimplex.vertexAt (m k q)))
          (by rw [sub_self]; exact isVanishingOn_zero _ _) (wu u).1 σ fun _ => mem_univ _
        rw [Pi.sub_apply, sub_eq_zero] at h
        simpa using h
      simp only [g', f', g, F, map_sub, map_sum, hF]
      rw [show ∀ a a' b b' : singularCochain (CyclicSurface N) ℚ 1,
        a - b - (a' - b') = a - a' - (b - b') from fun a a' b b' => by abel,
        ← Finset.sum_sub_distrib]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun u _ => ?_)
      rw [← sub_smul]
      have h := isVanishingOn_zero_iff.1 (hxg u k) (m k q)
        (edgeSet_eq (N := N) k ▸ mem_iUnion.2 ⟨q, hm k q⟩)
      rw [Pi.sub_apply, Pi.sub_apply, edgeCochain_apply k _ (hm k q), sub_eq_zero] at h
      rw [h]
    obtain ⟨c, hc⟩ : ∃ c, singularCoboundary ℚ (CyclicSurface N) ℚ 0 c =
        singularCochainMap ℚ ℚ 1 (slice (m k q)) (g' k) := by
      rw [hval]
      refine mem_singularCoboundaries_succ_iff.1 ?_
      let cls₁ : singularCocyclesB ℚ (CyclicSurface N) ℚ 1 →ₗ[ℚ]
        singularCohomologyB ℚ (CyclicSurface N) ℚ 1 := classHom 1
      have h : cls₁ ⟨_, hl k q⟩ = cls₁ (∑ u, R (L k q) u • wu u) := by
        rw [map_sum]
        simp only [map_smul]
        refine (hLeq k q).trans ((hcoord (L k q)).symm.trans (Finset.sum_congr rfl fun u _ => ?_))
        rw [← hwu u]
        rfl
      have h' := singularCohomologyB.mk_eq_mk_iff.1 h
      simpa [Submodule.coe_sum, e, g, m] using h'
    rw [edgeStar_eq_face (exists_vertex_eq k q).choose_spec.1 (exists_vertex_eq k q).choose_spec.2]
    refine exists_primitive_prod_face _ _ (exists_vertex_eq k q).choose ?_ hc.symm
    rw [← edgeStar_eq_face (exists_vertex_eq k q).choose_spec.1
      (exists_vertex_eq k q).choose_spec.2]
    exact hcl.mono (subset_iUnion (fun q => Prod.fst ⁻¹' edgeStar k q) q)
  choose h hh using hh
  refine ⟨x, ψ, f', h, ?_, hf', hh⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← hxeq u, ← hwu u]
  rfl

/-- **The second cohomology of the square is spanned** by the two top classes and the products of
classes of degree one. -/
theorem exists_eq_combination
    (z : singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2) :
    ∃ (a b : ℚ) (x : ZMod N × ZMod N → singularCohomologyB ℚ (CyclicSurface N) ℚ 1),
      z = a • singularCohomologyB.map ℚ ℚ 2 ContinuousMap.fst topClass +
        b • singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd topClass +
          ∑ u, crossClass (x u) (classOf (Pi.single u 1)) := by
  let P := CyclicSurface N × CyclicSurface N
  obtain ⟨φ₀, rfl⟩ := singularCohomologyB.exists_mk_eq z
  let cls : singularCocyclesB ℚ P ℚ 2 →ₗ[ℚ] singularCohomologyB ℚ P ℚ 2 := classHom 2
  obtain ⟨b, φ, hφ, hslice⟩ := exists_exact_on_slices φ₀
  obtain ⟨f, hf⟩ := exists_primitive_colours hslice
  obtain ⟨x, ψ, f', h, hψ, hf', hh⟩ := exists_subtract_products hf
  let g' : Fin 3 → singularCochain P ℚ 1 := fun k => f' (fstColour k) - f' (sndColour k)
  obtain ⟨p₀⟩ := (instPathConnectedSpace (N := N)).nonempty
  -- the numbers on the triangles
  let τ : Triangle N → ℚ := fun s => (h 0 + h 1 - h 2)
    (SingularSimplex.vertexAt (faceCentre Finset.univ Finset.univ_nonempty s, p₀))
  have hτ : IsVanishingOn
      (h 0 + h 1 - h 2 - singularCochainMap ℚ ℚ 0 ContinuousMap.fst (triangleCochain τ))
      (Prod.fst ⁻¹' tripleSet : Set P) := by
    rw [isVanishingOn_zero_iff]
    intro y hy
    obtain ⟨s, hs⟩ := mem_iUnion.1 (tripleSet_eq (N := N) ▸ hy : y.1 ∈ ⋃ s, triangleStar s)
    have hat : singularCochainMap ℚ ℚ 0 ContinuousMap.fst (triangleCochain τ)
        (SingularSimplex.vertexAt y) = τ s := by
      rw [singularCochainMap_apply, ← pieceCochain_apply pairwise_disjoint_triangleStar τ hs]
      exact congrArg _ (SingularSimplex.ext_toMap fun z => by
        rw [toMap_singularSimplexMap, SingularSimplex.vertexAt, SingularSimplex.vertexAt,
          SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
        rfl)
    rw [Pi.sub_apply, hat, sub_eq_zero]
    refine eq_centre_of_mem_prod_face Finset.univ _ s ?_ hs p₀
    intro σ hσ
    have hv : ∀ k, IsVanishingOn (g' k - singularCoboundary ℚ P ℚ 0 (h k))
        (Prod.fst ⁻¹' triangleStar s) := fun k =>
      (hh k).mono (preimage_mono fun z hz => edgeSet_eq (N := N) k ▸
        mem_iUnion.2 ⟨_, mem_edgeStar_of_mem_triangleStar hz k⟩)
    have := (((hv 2).sub (hv 0)).sub (hv 1)) σ hσ
    simp [g', fstColour, sndColour, map_sub, map_add] at this ⊢
    linarith
  -- subtract the top class of the first factor
  obtain ⟨τ₁, φ₁, f₁, h₁, hcl₁, hf₁, hh₁, hτ₁⟩ :
      ∃ τ₁, HasTriangleData (topClass (N := N)) τ₁ := exists_triangleData _
  set a := signedSum τ with ha
  set χ : singularCocyclesB ℚ P ℚ 2 :=
    φ - ψ - a • singularCocycleMap ℚ ℚ 2 ContinuousMap.fst φ₁ with hχdef
  obtain ⟨c, hc⟩ := exists_primitive_of_signedSum_eq_zero (X := P) ContinuousMap.fst
    (mem_singularCocycles_iff.1 χ.2)
    (f := fun k => f' k - a • singularCochainMap ℚ ℚ 1 ContinuousMap.fst (f₁ k))
    (h := fun k => h k - a • singularCochainMap ℚ ℚ 0 ContinuousMap.fst (h₁ k))
    (τ := τ - a • τ₁)
    (fun k => by
      have h' := (hf' k).sub (((hf₁ k).singularCochainMap ℚ ContinuousMap.fst).smul a)
      rw [hχdef, Submodule.coe_sub, Submodule.coe_smul, coe_singularCocycleMap, map_sub,
        map_smul, ← singularCochainMap_singularCoboundary]
      simp only [map_sub, smul_sub] at h'
      convert h' using 1 <;> first | abel | rfl)
    (fun k => by
      have h' := (hh k).sub (((hh₁ k).singularCochainMap ℚ ContinuousMap.fst).smul a)
      simp only [map_sub, smul_sub, singularCochainMap_singularCoboundary, map_smul] at h' ⊢
      convert h' using 1 <;> first | abel | rfl)
    (by
      have h' := hτ.sub ((hτ₁.singularCochainMap ℚ ContinuousMap.fst).smul a)
      have hlin : triangleCochain (τ - a • τ₁) = triangleCochain τ - a • triangleCochain τ₁ := by
        funext z
        simp only [triangleCochain, pieceCochain, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      simp only [hlin, map_sub, map_add, map_smul, smul_sub, smul_add] at h' ⊢
      convert h' using 1 <;> first | abel | rfl)
    (by
      rw [map_sub, map_smul, ← totalDegree_eq ⟨φ₁, f₁, h₁, hcl₁, hf₁, hh₁, hτ₁⟩,
        totalDegree_topClass, smul_eq_mul, mul_one, ← ha, sub_self])
  refine ⟨a, b, x, ?_⟩
  have hzero : cls χ = 0 :=
    singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨c, hc⟩)
  change cls φ = cls φ₀ - _ at hφ
  change cls ψ = _ at hψ
  rw [hχdef, map_sub, map_sub, map_smul, hψ, hφ,
    show cls (singularCocycleMap ℚ ℚ 2 ContinuousMap.fst φ₁) =
      singularCohomologyB.map ℚ ℚ 2 ContinuousMap.fst topClass by rw [← hcl₁]; rfl] at hzero
  change cls φ₀ = _
  rw [← sub_eq_zero, ← hzero]
  abel

end Knot.CassonGordon.CyclicSurface
