import Canon.Bridge.Proofs.DouglasReutter.Pachner.GenericDegree
import Canon.Bridge.Proofs.Pachner.PLEquiv
import Canon.Bridge.Proofs.Stellar.LinkedCycles
import Canon.DouglasReutter.SingularManifold

/-!
# The common subdivision of oriented complexes with a piecewise linear homeomorphism

An orientation-preserving piecewise linear homeomorphism of two oriented complexes of dimension
four gives a complex linked to both, up to renaming, with one cycle that every choice in the
carriers pushes to the chains of the two orientations.  The signs are compared at a generic
point of each 4-simplex, by linear algebra alone.

## Main results

* `Canon.Stellar.IsCycle.degreeSum_carried`: the degree of a carried cycle at a generic point.
* `DouglasReutter.SingularPachner.exists_common_cycle`: the common cycle.
-/

open Function Set Matrix Canon.Stellar

namespace Canon.Stellar

variable {d : ℕ}

/-- An open set is not covered by finitely many proper subspaces. -/
theorem exists_mem_forall_notMem {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] (W : ι → Submodule ℝ E) {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ z ∈ U, ∀ i, W i ≠ ⊤ → z ∉ W i := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ F : Finset ι, ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧
      ∀ i ∈ F, W i ≠ ⊤ → Disjoint V (W i : Set E) by
    obtain ⟨V, hVU, -, ⟨z, hz⟩, hV⟩ := h Finset.univ
    exact ⟨z, hVU hz, fun i hi hzi => Set.disjoint_left.1 (hV i (Finset.mem_univ i) hi) hz hzi⟩
  intro F
  induction F using Finset.induction with
  | empty => exact ⟨U, subset_rfl, hU, hne, by simp⟩
  | insert i F hi ih =>
    obtain ⟨V, hVU, hV, hVne, hd⟩ := ih
    by_cases htop : W i = ⊤
    · exact ⟨V, hVU, hV, hVne, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun h => absurd htop h, hd⟩⟩
    refine ⟨V \ W i, sdiff_subset.trans hVU, hV.sdiff (W i).closed_of_finiteDimensional, ?_, ?_⟩
    · by_contra h
      obtain ⟨x, hx⟩ := hVne
      refine htop (Submodule.eq_top_of_nonempty_interior' _ ⟨x, interior_maximal ?_ hV hx⟩)
      exact fun y hy => by_contra fun hyW => h ⟨y, hy, hyW⟩
    · refine (Finset.forall_mem_insert _ _ _).2 ⟨fun _ => disjoint_sdiff_left, fun j hj hj' =>
        (hd j hj hj').mono_left sdiff_subset⟩

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

omit [Fintype V] in
/-- The points of a face with at most `d + 1` vertices are determined by the coordinates at an
injective tuple of vertices contained in it; otherwise one of these coordinates vanishes. -/
theorem eq_image_or_exists_notMem {M : Finset V} (hM : M.card ≤ d + 1) {t : Fin (d + 1) → V}
    (ht : Injective t) : M = Finset.univ.image t ∨ ∃ j, t j ∉ M := by
  by_cases h : ∃ j, t j ∉ M
  · exact Or.inr h
  push Not at h
  refine Or.inl (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact h j
  · rwa [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]

variable {A : Set (Finset U)} {c : (Fin (d + 1) → U) →₀ ℤ} {car : U → Finset V}
  {K : Set (Finset V)}

omit [Fintype V] in
/-- The carriers of a simplex of a cycle on a carried complex span a member of the base. -/
theorem IsCycle.biUnion_car_mem (hc : IsCycle A c) (hA : Carried car K A)
    {s : Fin (d + 1) → U} (hs : s ∈ c.support) :
    (Finset.univ.biUnion fun i => car (s i)) ∈ K := by
  simpa [Finset.image_biUnion] using hA _ (hc.image_mem s hs)

/-- **The degree of a carried cycle.**  At a generic positive point of the coordinates at an
injective tuple `t`, a carried cycle with its vertices in their carriers has as degree the number
of orderings times the value at `t` of the cycle pushed along a choice in the carriers. -/
theorem IsCycle.degreeSum_carried (hc : IsCycle A c) (hA : Carried car K A)
    (hK : ∀ M ∈ K, M.card ≤ d + 1) (hlow : IsLowerSet K) {φ : U → V} (hφ : ∀ x, φ x ∈ car x)
    {q : U → V → ℝ} (hq : ∀ s ∈ c.support, ∀ i, q (s i) ∈ Canon.closedSimplex (car (s i)))
    {t : Fin (d + 1) → V} (ht : Injective t) {S : Set (Fin (d + 1) → ℝ)} {y : Fin (d + 1) → ℝ}
    (hy : IsGenericFor S y) (hpos : ∀ j, 0 < y j)
    (hqS : ∀ s ∈ c.support, ∀ i, q (s i) ∘ t ∈ S)
    (hS : ∀ v : V, (Pi.single v 1 : V → ℝ) ∘ t ∈ S) :
    degreeSum c (fun x => q x ∘ t) y = (d + 1).factorial * Stellar.push φ c t := by
  classical
  let T := c.support.biUnion fun s => Finset.univ.image s
  let P : U → Fin (d + 1) → ℝ := fun x => if x ∈ T then q x ∘ t else (Pi.single (φ x) 1) ∘ t
  let C : U → Set (Fin (d + 1) → ℝ) := fun x => (fun w => w ∘ t) '' Canon.closedSimplex (car x)
  have hδ : ∀ x, (Pi.single (φ x) 1 : V → ℝ) ∈ Canon.closedSimplex (car x) := fun x =>
    ⟨single_mem_stdSimplex ℝ _, fun v hv =>
      Pi.single_eq_of_ne (by rintro rfl; exact hv (hφ x)) _⟩
  have hP : ∀ x, P x ∈ S ∩ C x := fun x => by
    by_cases hx : x ∈ T
    · simp only [P, if_pos hx]
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxs
      exact ⟨hqS s hs i, _, hq s hs i, rfl⟩
    · simp only [P, if_neg hx]
      exact ⟨hS _, _, hδ x, rfl⟩
  have hmove : degreeSum c P y = degreeSum c (fun x => (Pi.single (φ x) 1 : V → ℝ) ∘ t) y := by
    refine hc.degreeSum_eq hy C hP (fun x => ⟨hS _, _, hδ x, rfl⟩) fun s hs => ?_
    rcases eq_image_or_exists_notMem (hK _ (hc.biUnion_car_mem hA hs)) ht with h | ⟨j, hj⟩
    · refine Or.inl ?_
      rintro i _ ⟨w, ⟨⟨-, hw1⟩, hw0⟩, rfl⟩
      rw [← hw1, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image t)) fun v _ hv =>
        hw0 v fun h' => hv (h ▸ Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h'⟩)]
      exact (Finset.sum_image fun a _ b _ h' => ht h').symm
    · refine Or.inr ⟨j, ?_⟩
      rintro i _ ⟨w, ⟨-, hw0⟩, rfl⟩
      exact hw0 _ fun h => hj (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h⟩)
  have hP' : degreeSum c (fun x => q x ∘ t) y = degreeSum c P y := by
    refine Finset.sum_congr rfl fun s hs => ?_
    show c s * degreeAt y (rowsAt _ s) = c s * degreeAt y (rowsAt P s)
    congr 2
    ext i j
    have hT : s i ∈ T := Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
    simp only [rowsAt, Matrix.of_apply, P, if_pos hT]
  rw [hP', hmove]
  have hz : IsCycle K (Stellar.push φ c) := by
    refine (hc.push φ (K := Set.univ) fun _ _ => trivial).mono fun w hw => ?_
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push hw
    refine hlow (fun v hv => ?_) (hc.biUnion_car_mem hA hs)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hφ _⟩
  rw [show (fun x => (Pi.single (φ x) 1 : V → ℝ) ∘ t) =
    (fun v => (Pi.single v 1 : V → ℝ) ∘ t) ∘ φ from rfl, ← degreeSum_push]
  generalize Stellar.push φ c = z at hz ⊢
  -- only the orderings of `t` count
  let O : Finset (Fin (d + 1) → V) :=
    Finset.univ.image fun π : Equiv.Perm (Fin (d + 1)) => t ∘ π
  have hzero : ∀ w ∈ z.support, w ∉ O →
      z w * degreeAt y (rowsAt (fun v => (Pi.single v 1 : V → ℝ) ∘ t) w) = 0 := fun w hw hwO => by
    obtain ⟨j, hj⟩ : ∃ j, t j ∉ Set.range w := by
      by_contra hall
      push Not at hall
      choose f hf using hall
      have hf' : Injective f := fun a b h => ht (by rw [← hf a, h, hf b])
      let π := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf')
      refine hwO (Finset.mem_image.2 ⟨π.symm, Finset.mem_univ _, funext fun k => ?_⟩)
      rw [Function.comp_apply, ← hf]
      exact congrArg w (π.apply_symm_apply k)
    rw [degreeAt_eq_zero_of_column (j := j) fun i => ?_, mul_zero]
    exact Pi.single_eq_of_ne (fun h => hj ⟨i, h.symm⟩) _
  have hperm : ∀ π : Equiv.Perm (Fin (d + 1)),
      degreeAt y (rowsAt (fun v => (Pi.single v 1 : V → ℝ) ∘ t) (t ∘ π)) =
        (Equiv.Perm.sign π : ℤ) := fun π => by
    have hone : rowsAt (fun v => (Pi.single v 1 : V → ℝ) ∘ t) t = 1 := by
      ext i j
      simp [rowsAt, Matrix.one_apply, Pi.single_apply, ht.eq_iff, eq_comm]
    rw [show rowsAt (fun v => (Pi.single v 1 : V → ℝ) ∘ t) (t ∘ π) =
      (rowsAt (fun v => (Pi.single v 1 : V → ℝ) ∘ t) t).submatrix π id from rfl,
      degreeAt_comp_perm, hone, degreeAt, if_pos ⟨y, hpos, vecMul_one y⟩]
    simp
  have hinj : Injective fun π : Equiv.Perm (Fin (d + 1)) => t ∘ π := fun π ρ h =>
    Equiv.ext fun i => ht (congrFun h i)
  calc degreeSum z (fun v => (Pi.single v 1 : V → ℝ) ∘ t) y
      = ∑ w ∈ O, z w * degreeAt y (rowsAt (fun v => (Pi.single v 1 : V → ℝ) ∘ t) w) := by
        rw [degreeSum, Finsupp.sum_of_support_subset z
          (Finset.subset_union_left (s₂ := O))
          (fun w a => a * degreeAt y (rowsAt (fun v => (Pi.single v 1 : V → ℝ) ∘ t) w))
          fun _ _ => zero_mul _]
        refine (Finset.sum_subset Finset.subset_union_right fun w hw hwO => ?_).symm
        exact hzero w ((Finset.mem_union.1 hw).resolve_right hwO) hwO
    _ = ∑ π : Equiv.Perm (Fin (d + 1)), z t := by
        rw [Finset.sum_image fun a _ b _ h => hinj h]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [hperm, hz.apply_perm, mul_comm (Equiv.Perm.sign π : ℤ), mul_assoc, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, mul_one]
    _ = ((d + 1).factorial : ℤ) * z t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]

end Canon.Stellar

namespace DouglasReutter.SingularPachner

open Geometry.SimplicialComplex AbstractSimplicialComplex

variable {n m : ℕ} {K : AbstractSimplicialComplex (Fin n)} {L : AbstractSimplicialComplex (Fin m)}

/-- The coordinate realisation is the standard one. -/
theorem mem_space_iff_mem_geometricRealization (K : AbstractSimplicialComplex (Fin n))
    (x : Fin n →₀ ℝ) :
    x ∈ K.toPreAbstractSimplicialComplex.realization.space ↔
      (x : Fin n → ℝ) ∈ Canon.geometricRealization K := by
  refine (mem_space_onFinsupp _ x).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨s, hs, h0, h1, hout⟩
    refine mem_iUnion₂.2 ⟨s, hs, ⟨h0, ?_⟩, hout⟩
    rw [← h1]
    exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hout v hv).symm
  · obtain ⟨s, hs, ⟨h0, h1⟩, hout⟩ := mem_iUnion₂.1 h
    exact ⟨s, hs, h0, (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hout v hv).trans h1,
      hout⟩

/-- The point of the realisation with given coordinates. -/
noncomputable def point (K : AbstractSimplicialComplex (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ Canon.geometricRealization K) :
    K.toPreAbstractSimplicialComplex.realization.space :=
  ⟨(Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).symm x,
    (mem_space_iff_mem_geometricRealization K _).2 hx⟩

open Classical in
/-- A map of realisations in coordinates. -/
noncomputable def coords
    (f : K.toPreAbstractSimplicialComplex.realization.space →
      L.toPreAbstractSimplicialComplex.realization.space) (x : Fin n → ℝ) : Fin m → ℝ :=
  if h : x ∈ Canon.geometricRealization K then ((f (point K h)).1 : Fin m → ℝ) else 0

/-- A piecewise linear map of realisations is piecewise affine in coordinates. -/
theorem isPiecewiseAffineOn_coords
    (f : K.toPreAbstractSimplicialComplex.realization.space →
      L.toPreAbstractSimplicialComplex.realization.space)
    (hf : K.toPreAbstractSimplicialComplex.realization.IsPLMap fun x => (f x : Fin m →₀ ℝ)) :
    Canon.IsPiecewiseAffineOn (coords f) (Canon.geometricRealization K) := by
  obtain ⟨-, T, hT, hTK, hg⟩ := hf
  choose g hg using hg
  have := hT.to_subtype
  let ε := Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)
  let C : T.faces → Set (Fin n → ℝ) := fun t =>
    ε.toLinearMap '' convexHull ℝ ((t : Finset (Fin n →₀ ℝ)) : Set (Fin n →₀ ℝ))
  have hmem : ∀ (t : T.faces), ∀ y ∈ convexHull ℝ ((t : Finset (Fin n →₀ ℝ)) : Set (Fin n →₀ ℝ)),
      y ∈ K.toPreAbstractSimplicialComplex.realization.space := fun t y hy =>
    hTK.subset (T.convexHull_subset_space t.2 hy)
  have hU : Canon.geometricRealization K = ⋃ t, C t := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun t => ?_)
    · obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (hTK.symm.subset (point K hx).2)
      exact mem_iUnion.2 ⟨⟨t, ht⟩, _, hxt, ε.apply_symm_apply x⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (mem_space_iff_mem_geometricRealization K y).1 (hmem t y hy)
  rw [hU]
  refine PreAbstractSimplicialComplex.isPiecewiseAffineOn_of_finite_cover C (fun t => ?_)
    (fun t => (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).toLinearMap.toAffineMap.comp
      ((g t t.2).comp ε.symm.toLinearMap.toAffineMap)) ?_
  · show IsClosed (_ '' _)
    rw [LinearMap.image_convexHull]
    exact ((t.1.finite_toSet.image _).isCompact_convexHull ℝ).isClosed
  · rintro t _ ⟨y, hy, rfl⟩
    have hx : ε.toLinearMap y ∈ Canon.geometricRealization K :=
      (mem_space_iff_mem_geometricRealization K y).1 (hmem t y hy)
    rw [coords, dif_pos hx]
    simp only [AffineMap.comp_apply, LinearMap.coe_toAffineMap, LinearEquiv.coe_coe,
      ε.symm_apply_apply]
    rw [← hg t t.2 ⟨y, hmem t y hy⟩ hy]
    have e : point K hx = ⟨y, hmem t y hy⟩ := Subtype.ext (ε.symm_apply_apply y)
    rw [e]
    rfl

/-- **A piecewise linear homeomorphism of realisations in coordinates.** -/
theorem exists_plHomeomorph
    (e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization) :
    ∃ g : Canon.PLHomeomorph K L, ∀ x : K.toPreAbstractSimplicialComplex.realization.space,
      g.toFun (x : Fin n →₀ ℝ) = (e.toEquiv x : Fin m →₀ ℝ) := by
  have hto : ∀ x : K.toPreAbstractSimplicialComplex.realization.space,
      coords e.toEquiv (x : Fin n →₀ ℝ) = (e.toEquiv x : Fin m →₀ ℝ) := fun x => by
    have h := (mem_space_iff_mem_geometricRealization K x.1).1 x.2
    rw [coords, dif_pos h,
      show point K h = x from Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply _)]
  have hinv : ∀ x : L.toPreAbstractSimplicialComplex.realization.space,
      coords e.toEquiv.symm (x : Fin m →₀ ℝ) = (e.toEquiv.symm x : Fin n →₀ ℝ) := fun x => by
    have h := (mem_space_iff_mem_geometricRealization L x.1).1 x.2
    rw [coords, dif_pos h,
      show point L h = x from Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply _)]
  refine ⟨⟨coords e.toEquiv, coords e.toEquiv.symm, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, isPiecewiseAffineOn_coords _ e.isPLMap_toFun,
    isPiecewiseAffineOn_coords _ e.isPLMap_invFun⟩, hto⟩
  · rw [coords, dif_pos hx]
    exact (mem_space_iff_mem_geometricRealization L _).1 (Subtype.coe_prop _)
  · rw [coords, dif_pos hx]
    exact (mem_space_iff_mem_geometricRealization K _).1 (Subtype.coe_prop _)
  · show coords e.toEquiv.symm (coords e.toEquiv x) = x
    conv_lhs => arg 2; rw [coords, dif_pos hx]
    rw [hinv, Equiv.symm_apply_apply]
    exact (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).apply_symm_apply x
  · show coords e.toEquiv (coords e.toEquiv.symm x) = x
    conv_lhs => arg 2; rw [coords, dif_pos hx]
    rw [hto, Equiv.apply_symm_apply]
    exact (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin m)).apply_symm_apply x

/-- A combination of points of closed simplices of faces that lie in one face is in the cone. -/
theorem sum_smul_mem_coneOn {V ι : Type*} [Fintype V] [Fintype ι] {K : AbstractSimplicialComplex V}
    {M : Finset V} (hM : M ∈ baseFaces K) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {p : ι → V → ℝ}
    (hp : ∀ i, p i ∈ Canon.closedSimplex M) : ∑ i, a i • p i ∈ coneOn (baseFaces K) := by
  refine ⟨fun v => ?_, M, hM, fun v hv => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) ((hp i).1.1 v)
  · by_contra h
    refine hv ?_
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [(hp i).2 v h]

/-- The coordinates of a combination at a tuple of vertices. -/
theorem vecMul_rowsAt {V U : Type*} (p : U → V → ℝ) (t : Fin 5 → V) (s : Fin 5 → U)
    (a : Fin 5 → ℝ) :
    vecMul a (rowsAt (fun x => p x ∘ t) s) = (∑ i, a i • p (s i)) ∘ t := by
  funext j
  simp [vecMul, dotProduct, rowsAt, Finset.sum_apply]

/-- A map of the vertices of a simplex extends affinely if it does in terms of the vertices. -/
theorem affine_on_simplex {U E F : Type*} [DecidableEq U] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {s : Fin 5 → U} (hinj : Injective s) (g : E → F) (p : U → E)
    (h : ∀ a : U → ℝ, (∀ x ∈ Finset.univ.image s, 0 ≤ a x) →
      ∑ x ∈ Finset.univ.image s, a x = 1 →
        g (∑ x ∈ Finset.univ.image s, a x • p x) = ∑ x ∈ Finset.univ.image s, a x • g (p x))
    (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    g (∑ i, w i • p (s i)) = ∑ i, w i • g (p (s i)) := by
  have ha : ∀ i, Function.extend s w 0 (s i) = w i := fun i => hinj.extend_apply _ _ i
  have h' := h (Function.extend s w 0)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (ha i).symm ▸ hw i)
    (by
      rw [Finset.sum_image fun i _ j _ h => hinj h, ← hw1]
      exact Finset.sum_congr rfl fun i _ => ha i)
  rw [Finset.sum_image fun i _ j _ h => hinj h, Finset.sum_image fun i _ j _ h => hinj h] at h'
  simpa only [ha] using h'

/-- A larger face has a larger closed simplex. -/
theorem closedSimplex_mono {V : Type*} [Fintype V] {M N : Finset V} (h : M ⊆ N) {x : V → ℝ}
    (hx : x ∈ Canon.closedSimplex M) : x ∈ Canon.closedSimplex N :=
  ⟨hx.1, fun v hv => hx.2 v fun h' => hv (h h')⟩

/-- Two non-zero numbers with signs of non-negative product have proportional signs. -/
theorem sign_eq_of_mul_nonneg {a b : ℤˣ} {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : 0 ≤ ((a : ℤ) : ℝ) * x * (((b : ℤ) : ℝ) * y)) :
    (SignType.sign y : ℤ) = (a : ℤ) * (b : ℤ) * (SignType.sign x : ℤ) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases lt_or_gt_of_ne hx with h₁ | h₁ <;> rcases lt_or_gt_of_ne hy with h₂ | h₂ <;>
    simp [h₁, h₂] at h ⊢ <;> nlinarith

/-- **The two signs of one simplex of a common subdivision.**  At corresponding generic points of
a 4-simplex of either complex, the sign of a simplex on which the homeomorphism is affine changes
by the orientations of the two. -/
theorem degreeAt_rowsAt_eq {o : K.stdTriangulation.Orientation 4}
    {o' : L.stdTriangulation.Orientation 4}
    {e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization} {g : Canon.PLHomeomorph K L}
    {U : Type*} {p : U → Fin n → ℝ} {s : Fin 5 → U}
    (hdim : ∀ M ∈ baseFaces K, M.card ≤ 5) (hdim' : ∀ M ∈ baseFaces L, M.card ≤ 5)
    (he : IsOrientationPreservingPL e o o')
    (hg : ∀ x : K.toPreAbstractSimplicialComplex.realization.space,
      g.toFun (x : Fin n →₀ ℝ) = (e.toEquiv x : Fin m →₀ ℝ))
    {MK : Finset (Fin n)} {ML : Finset (Fin m)} (hMK : MK ∈ baseFaces K) (hML : ML ∈ baseFaces L)
    (hpM : ∀ i, p (s i) ∈ Canon.closedSimplex MK)
    (hqM : ∀ i, g.toFun (p (s i)) ∈ Canon.closedSimplex ML)
    (haff : ∀ w : Fin 5 → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      g.toFun (∑ i, w i • p (s i)) = ∑ i, w i • g.toFun (p (s i)))
    {u : K.stdTriangulation.Simplex 4} {t : L.stdTriangulation.Simplex 4}
    {x : Fin n → ℝ} {y : Fin m → ℝ} (hx0 : ∀ v ∉ u.1, x v = 0)
    (hxpos : ∀ j, 0 < x (u.vertex j)) (hy0 : ∀ v ∉ t.1, y v = 0)
    (hypos : ∀ j, 0 < y (t.vertex j)) (hGx : coneMap g.toFun x = y)
    (hGy : coneMap g.invFun y = x) {SK SL : Set (Fin 5 → ℝ)}
    (hgenK : IsGenericFor SK (x ∘ u.vertex)) (hgenL : IsGenericFor SL (y ∘ t.vertex))
    (hmemK : ∀ i, p (s i) ∘ u.vertex ∈ SK) (hmemL : ∀ i, g.toFun (p (s i)) ∘ t.vertex ∈ SL) :
    degreeAt (y ∘ t.vertex) (rowsAt (fun v => g.toFun (p v) ∘ t.vertex) s) =
      (o.sign u : ℤ) * (o'.sign t : ℤ) *
        degreeAt (x ∘ u.vertex) (rowsAt (fun v => p v ∘ u.vertex) s) := by
  have hu1 : Finset.univ.image u.vertex = u.1 := Finset.image_orderEmbOfFin_univ _ _
  have ht1 : Finset.univ.image t.vertex = t.1 := Finset.image_orderEmbOfFin_univ _ _
  set PK := rowsAt (fun v => p v ∘ u.vertex) s with hPK_def
  set PL := rowsAt (fun v => g.toFun (p v) ∘ t.vertex) s with hPL_def
  have hGsum : ∀ a : Fin 5 → ℝ, (∀ i, 0 < a i) →
      coneMap g.toFun (∑ i, a i • p (s i)) = ∑ i, a i • g.toFun (p (s i)) := fun a ha => by
    have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
    have htot : ∑ v, (∑ i, a i • p (s i)) v = ∑ i, a i := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, (hpM i).1.2, mul_one]
    rw [coneMap, htot, Finset.smul_sum]
    simp only [smul_smul]
    rw [haff (fun i => (∑ i, a i)⁻¹ * a i)
      (fun i => (mul_pos (inv_pos.2 hsum) (ha i)).le)
      (by rw [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_inv_cancel_left₀ hsum.ne']
  have hsupp : ∀ (a : Fin 5 → ℝ) {k : ℕ} {M : Finset (Fin k)} {f : Fin 5 → Fin k → ℝ},
      (∀ i, f i ∈ Canon.closedSimplex M) → ∀ v ∉ M, (∑ i, a i • f i) v = 0 := by
    intro a k M f hf v hv
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [(hf i).2 v hv]
  have hrestrict : ∀ {k : ℕ} {M N : Finset (Fin k)} {v : Fin 5 → Fin k} {f b : Fin k → ℝ},
      Finset.univ.image v = N → (∀ w ∉ M, f w = 0) → M = N → (∀ w ∉ N, b w = 0) →
      f ∘ v = b ∘ v → f = b := by
    intro k M N v f b hv hf hMN hb h
    funext w
    by_cases hw : w ∈ N
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hv.symm ▸ hw)
      exact congrFun h j
    · rw [hf w (hMN ▸ hw), hb w hw]
  have hLK : ∀ a : Fin 5 → ℝ, (∀ i, 0 < a i) → vecMul a PL = y ∘ t.vertex →
      vecMul a PK = x ∘ u.vertex ∧ MK = u.1 ∧ ML = t.1 := by
    intro a ha h
    rw [hPL_def, vecMul_rowsAt (fun v => g.toFun (p v))] at h
    have hMLt : ML = t.1 := by
      rcases eq_image_or_exists_notMem (d := 4) (hdim' _ hML) t.vertex.injective with h' | ⟨j, hj⟩
      · exact h'.trans ht1
      · exact absurd ((congrFun h j).symm.trans (hsupp a hqM _ hj)) (hypos j).ne'
    have hp' : ∑ i, a i • p (s i) = x := by
      rw [← coneMap_leftInvOn g.mapsTo g.leftInvOn
        (sum_smul_mem_coneOn hMK (fun i => (ha i).le) hpM), hGsum a ha,
        hrestrict ht1 (hsupp a hqM) hMLt hy0 h, hGy]
    refine ⟨by rw [hPK_def, vecMul_rowsAt, hp'], ?_, hMLt⟩
    rcases eq_image_or_exists_notMem (d := 4) (hdim _ hMK) u.vertex.injective with h' | ⟨j, hj⟩
    · exact h'.trans hu1
    · exact absurd (hp' ▸ hsupp a hpM _ hj) (hxpos j).ne'
  have hKL : ∀ a : Fin 5 → ℝ, (∀ i, 0 < a i) → vecMul a PK = x ∘ u.vertex →
      vecMul a PL = y ∘ t.vertex := by
    intro a ha h
    rw [hPK_def, vecMul_rowsAt] at h
    have hMKu : MK = u.1 := by
      rcases eq_image_or_exists_notMem (d := 4) (hdim _ hMK) u.vertex.injective with h' | ⟨j, hj⟩
      · exact h'.trans hu1
      · exact absurd ((congrFun h j).symm.trans (hsupp a hpM _ hj)) (hxpos j).ne'
    rw [hPL_def, vecMul_rowsAt (fun v => g.toFun (p v)), ← hGsum a ha,
      hrestrict hu1 (hsupp a hpM) hMKu hx0 h, hGx]
  by_cases hex : ∃ a : Fin 5 → ℝ, (∀ i, 0 < a i) ∧ vecMul a PL = y ∘ t.vertex
  swap
  · have hexK : ¬ ∃ a : Fin 5 → ℝ, (∀ i, 0 < a i) ∧ vecMul a PK = x ∘ u.vertex :=
      fun ⟨a, ha, h⟩ => hex ⟨a, ha, hKL a ha h⟩
    simp [degreeAt, if_neg hex, if_neg hexK]
  obtain ⟨a, ha, haL⟩ := hex
  obtain ⟨haK, hMKu, hMLt⟩ := hLK a ha haL
  have hdK : PK.det ≠ 0 := det_ne_zero_of_isGenericFor hgenK hmemK haK
  have hdL : PL.det ≠ 0 := det_ne_zero_of_isGenericFor hgenL hmemL haL
  have hpR : ∀ i, p (s i) ∈ Canon.geometricRealization K := fun i =>
    mem_iUnion₂.2 ⟨u.1, u.2.1, hMKu ▸ hpM i⟩
  have hpoint : ∀ i, ((point K (hpR i)).1 : Fin n → ℝ) = p (s i) := fun i =>
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).apply_symm_apply _
  have hepoint : ∀ i, ((e.toEquiv (point K (hpR i))).1 : Fin m → ℝ) = g.toFun (p (s i)) :=
    fun i => by rw [← hg, hpoint]
  have hcond := he u t (fun i => point K (hpR i))
    (fun i v hv => by rw [hpoint]; exact (hpM i).2 v (hMKu ▸ hv))
    (fun i v hv => by rw [hepoint]; exact (hqM i).2 v (hMLt ▸ hv))
    (fun w hw z hz => by
      refine DFunLike.coe_injective ?_
      rw [← hg, hz]
      simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, hpoint, hepoint]
      exact haff w hw.1 hw.2)
  have hdetK : (Matrix.of fun i j => ((point K (hpR i)).1 : Fin n →₀ ℝ) (u.vertex j)) = PK :=
    Matrix.ext fun i j => congrFun (hpoint i) _
  have hdetL : (Matrix.of fun i j => ((e.toEquiv (point K (hpR i))).1 : Fin m →₀ ℝ)
      (t.vertex j)) = PL := Matrix.ext fun i j => congrFun (hepoint i) _
  rw [hdetK, hdetL] at hcond
  rw [degreeAt, degreeAt, if_pos ⟨a, ha, haL⟩, if_pos ⟨a, ha, haK⟩]
  exact sign_eq_of_mul_nonneg hdK hdL hcond

/-- **The common cycle of an orientation-preserving piecewise linear homeomorphism.** -/
theorem exists_common_cycle (hK : ∀ M ∈ K.faces, M.card ≤ 5) (hL : ∀ M ∈ L.faces, M.card ≤ 5)
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    {e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization}
    (he : IsOrientationPreservingPL e o o') :
    ∃ (A : Set (Finset (Label (Fin n)))) (r : Label (Fin n) → Label (Fin m))
      (c : (Fin 5 → Label (Fin n)) →₀ ℤ),
      Linked carrier (baseFaces K) (labelledFaces K) A ∧ InjOn r (verts A) ∧
      Linked carrier (baseFaces L) (labelledFaces L) (Finset.image r '' A) ∧ IsCycle A c ∧
      (∀ φ : Label (Fin n) → Fin n, (∀ x, φ x ∈ carrier x) → push φ c = topChain o) ∧
      ∀ ψ : Label (Fin m) → Fin m, (∀ x, ψ x ∈ carrier x) → push ψ (push r c) = topChain o' := by
  classical
  obtain ⟨g, hg⟩ := exists_plHomeomorph e
  obtain ⟨A, r, p, hA, hr, hB, hp, hlin, -⟩ := exists_common_subdivision g
  have hdim : ∀ M ∈ baseFaces K, M.card ≤ 4 + 1 := by
    rintro M (rfl | hM)
    exacts [by simp, hK M hM]
  have hdim' : ∀ M ∈ baseFaces L, M.card ≤ 4 + 1 := by
    rintro M (rfl | hM)
    exacts [by simp, hL M hM]
  have hcA := hA.carried_of_base
  have hcB : Carried (carrier ∘ r) (baseFaces L) A := fun s hs => by
    simpa [Finset.image_biUnion, Function.comp_def] using
      hB.carried_of_base _ (mem_image_of_mem _ hs)
  let φ₀ : Label (Fin n) → Fin n := fun x => (carrier_nonempty x).choose
  have hφ₀ : ∀ x, φ₀ x ∈ carrier x := fun x => (carrier_nonempty x).choose_spec
  obtain ⟨c, hc, hc₀⟩ := (hA.bijOn_push hdim hφ₀).surjOn
    (isCycle_topChain (by norm_num : (4 : ℕ) ≠ 0) o)
  have hφ : ∀ φ : Label (Fin n) → Fin n, (∀ x, φ x ∈ carrier x) → push φ c = topChain o :=
    fun φ hφ => (hc.push_eq_push hdim hcA (fun x _ => hφ x) fun x _ => hφ₀ x).trans hc₀
  refine ⟨A, r, c, hA, hr, hB, hc, hφ, fun ψ hψ => ?_⟩
  rw [push_push]
  have hverts : ∀ s ∈ c.support, ∀ i, s i ∈ verts A := fun s hs i =>
    ⟨_, hc.image_mem s hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  let q : Label (Fin n) → Fin m → ℝ := fun x => g.toFun (p x)
  have hps : ∀ s ∈ c.support, ∀ i, p (s i) ∈ Canon.closedSimplex (carrier (s i)) :=
    fun s hs i => (hp _ (hverts s hs i)).1
  have hqs : ∀ s ∈ c.support, ∀ i, q (s i) ∈ Canon.closedSimplex ((carrier ∘ r) (s i)) :=
    fun s hs i => (hp _ (hverts s hs i)).2
  have hz : IsCycle (baseFaces L) (push (ψ ∘ r) c) := by
    refine (hc.push _ (K := Set.univ) fun _ _ => trivial).mono fun w hw => ?_
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push hw
    refine isLowerSet_baseFaces L (fun v hv => ?_) (hc.biUnion_car_mem hcB hs)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hψ _⟩
  refine eq_topChain (by norm_num : (4 : ℕ) ≠ 0) o' hz fun t => ?_
  -- the homogeneous maps
  set G := coneMap g.toFun with hG_def
  set G' := coneMap g.invFun with hG'_def
  have hG'mem : MapsTo G' (coneOn (baseFaces L)) (coneOn (baseFaces K)) :=
    mapsTo_coneMap g.mapsTo_inv
  have hGG' : LeftInvOn G' G (coneOn (baseFaces K)) := coneMap_leftInvOn g.mapsTo g.leftInvOn
  have hG'G : LeftInvOn G G' (coneOn (baseFaces L)) := coneMap_leftInvOn g.mapsTo_inv g.rightInvOn
  -- the coordinates of the simplex
  let ι : (Fin 5 → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    Fintype.linearCombination ℝ fun j => Pi.single (t.vertex j) 1
  have htv : Injective t.vertex := t.vertex.injective
  have hι : ∀ z j, ι z (t.vertex j) = z j := fun z j => by
    simp [ι, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply, htv.eq_iff]
  have hι0 : ∀ z v, v ∉ t.1 → ι z v = 0 := fun z v hv => by
    simp only [ι, Fintype.linearCombination_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    exact fun h => hv (h ▸ Finset.orderEmbOfFin_mem _ _ _)
  have ht1 : Finset.univ.image t.vertex = t.1 := Finset.image_orderEmbOfFin_univ _ _
  have hιcomp : ∀ w : Fin m → ℝ, (∀ v ∉ t.1, w v = 0) → ι (w ∘ t.vertex) = w := fun w hw => by
    funext v
    by_cases hv : v ∈ t.1
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (ht1.symm ▸ hv)
      exact hι _ j
    · rw [hι0 _ v hv, hw v hv]
  have hιcone : ∀ z : Fin 5 → ℝ, (∀ j, 0 < z j) → ι z ∈ coneOn (baseFaces L) \ {0} := by
    intro z hz
    refine ⟨⟨fun v => ?_, t.1, Or.inr t.2.1, fun v hv => ?_⟩, fun h => (hz 0).ne' ?_⟩
    · by_cases hv : v ∈ t.1
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (ht1.symm ▸ hv)
        exact (hι z j).symm ▸ (hz j).le
      · exact (hι0 z v hv).ge
    · by_contra h
      exact hv (hι0 z v h)
    · rw [← hι z 0, mem_singleton_iff.1 h]
      rfl
  -- a region where the inverse map is linear
  let g' : Canon.PLHomeomorph L K := ⟨g.invFun, g.toFun, g.mapsTo_inv, g.mapsTo, g.rightInvOn,
    g.leftInvOn, g.isPiecewiseAffineOn_inv, g.isPiecewiseAffineOn⟩
  obtain ⟨k, F, hF⟩ := exists_linearizing_family_map g'
  have hopen : IsOpen {z : Fin 5 → ℝ | ∀ j, 0 < z j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  obtain ⟨y₁, hy₁, hy₁F⟩ := exists_mem_forall_notMem
    (fun i : Fin k => LinearMap.ker (F i ∘ₗ ι)) hopen ⟨fun _ => 1, fun _ => one_pos⟩
  have hzeroF : ∀ i, F i (ι y₁) = 0 → F i ∘ₗ ι = 0 := fun i hi => by
    by_contra h
    exact hy₁F i (fun htop => h (LinearMap.ker_eq_top.1 htop)) hi
  obtain ⟨l, hl⟩ := hF _ ⟨ι y₁, hιcone y₁ hy₁, rfl⟩
  let M : (Fin 5 → ℝ) →ₗ[ℝ] (Fin n → ℝ) := l ∘ₗ ι
  set R : Set (Fin 5 → ℝ) := {z | ∀ j, 0 < z j} ∩
    ⋂ i : Fin k, {z | F i (ι y₁) ≠ 0 → 0 < F i (ι z) * F i (ι y₁)} with hR_def
  have hRopen : IsOpen R := by
    refine hopen.inter (isOpen_iInter_of_finite fun i => ?_)
    by_cases h : F i (ι y₁) = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_iff, true_implies]
      exact isOpen_lt continuous_const
        (((F i ∘ₗ ι).continuous_of_finiteDimensional).mul continuous_const)
  have hy₁R : y₁ ∈ R := ⟨hy₁, mem_iInter.2 fun i h => mul_self_pos.2 h⟩
  have hM : ∀ z ∈ R, G' (ι z) = M z := fun z hz => by
    refine hl _ (hιcone z hz.1).1 fun i => Or.inr ?_
    rcases i with v | i
    · simp only [signs_inl]
      by_cases hv : v ∈ t.1
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (ht1.symm ▸ hv)
        rw [hι, hι, sign_pos (hz.1 j), sign_pos (hy₁ j)]
      · rw [hι0 z v hv, hι0 y₁ v hv]
    · show SignType.sign (F i (ι z)) = SignType.sign (F i (ι y₁))
      by_cases h : F i (ι y₁) = 0
      · rw [h]
        exact congrArg _ (LinearMap.congr_fun (hzeroF i h) z)
      · have := mem_iInter.1 hz.2 i h
        rcases (lt_or_gt_of_ne h) with h' | h'
        · rw [sign_neg h', sign_neg (neg_of_mul_pos_left this h'.le)]
        · rw [sign_pos h', sign_pos (pos_of_mul_pos_left this h'.le)]
  have hMinj : Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun d hd => ?_
    have hcont : Continuous fun ε : ℝ => y₁ + ε • d := by fun_prop
    obtain ⟨ε, hε, hεR⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ y₁ + ε • d ∈ R := by
      have h := (hcont.tendsto 0).eventually (hRopen.mem_nhds (by simpa using hy₁R))
      obtain ⟨ε, hε, hε'⟩ := (h.filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
      exact ⟨ε, hε', hε⟩
    have h := congrArg G ((hM _ hεR).trans (by rw [map_add, map_smul, hd, smul_zero, add_zero,
      ← hM _ hy₁R] : M (y₁ + ε • d) = G' (ι y₁)))
    rw [hG'G (hιcone _ hεR.1).1, hG'G (hιcone _ hy₁).1, map_add, add_eq_left] at h
    funext j
    have hj := congrFun h (t.vertex j)
    rw [hι, Pi.zero_apply] at hj
    simpa [hε] using hj
  -- the simplex of the first complex
  obtain ⟨z₀, hz₀, hz₀v⟩ := exists_mem_forall_notMem
    (fun v : Fin n => LinearMap.ker (LinearMap.proj v ∘ₗ M)) hRopen ⟨y₁, hy₁R⟩
  obtain ⟨-, s₀, hs₀, hsupp⟩ : M z₀ ∈ coneOn (baseFaces K) :=
    hM z₀ hz₀ ▸ hG'mem (hιcone _ hz₀.1).1
  have hout : ∀ v ∉ s₀, ∀ z, M z v = 0 := fun v hv z => by
    by_contra h
    refine hv (hsupp v fun h0 => hz₀v v (fun htop => h ?_) h0)
    exact LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) z
  have hs₀card : s₀.card = 4 + 1 := by
    refine le_antisymm (hdim _ hs₀) ?_
    let Ms : (Fin 5 → ℝ) →ₗ[ℝ] (s₀ → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : s₀ → Fin n) ∘ₗ M
    have : Injective Ms := fun a b h => hMinj (funext fun v => by
      by_cases hv : v ∈ s₀
      · exact congrFun h ⟨v, hv⟩
      · rw [hout v hv, hout v hv])
    simpa using LinearMap.finrank_le_finrank_of_injective this
  obtain ⟨u, hu⟩ : ∃ u : K.stdTriangulation.Simplex 4, u.1 = s₀ :=
    ⟨⟨s₀, hs₀.resolve_left (fun h => by simp [h] at hs₀card), hs₀card⟩, rfl⟩
  have huv : Injective u.vertex := u.vertex.injective
  have hu1 : Finset.univ.image u.vertex = u.1 := Finset.image_orderEmbOfFin_univ _ _
  let Mu : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.funLeft ℝ ℝ u.vertex ∘ₗ M
  have hMu : Surjective Mu := by
    refine LinearMap.injective_iff_surjective.1 fun a b h => hMinj (funext fun v => ?_)
    by_cases hv : v ∈ u.1
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hu1.symm ▸ hv)
      exact congrFun h j
    · rw [hout v (hu ▸ hv), hout v (hu ▸ hv)]
  -- a generic point
  let T := c.support.biUnion fun s => Finset.univ.image s
  let SK : Set (Fin 5 → ℝ) := (fun x => p x ∘ u.vertex) '' T ∪
    Set.range fun v : Fin n => (Pi.single v 1 : Fin n → ℝ) ∘ u.vertex
  let SL : Set (Fin 5 → ℝ) := (fun x => q x ∘ t.vertex) '' T ∪
    Set.range fun v : Fin m => (Pi.single v 1 : Fin m → ℝ) ∘ t.vertex
  have : Finite SK := ((T.finite_toSet.image _).union (Set.finite_range _)).to_subtype
  have : Finite SL := ((T.finite_toSet.image _).union (Set.finite_range _)).to_subtype
  obtain ⟨z, hzR, hzW⟩ := exists_mem_forall_notMem
    (Sum.elim (fun v : Fin 4 → SL => Submodule.span ℝ (Set.range fun i => (v i : Fin 5 → ℝ)))
      (Sum.elim (fun v : Fin 4 → SK =>
          (Submodule.span ℝ (Set.range fun i => (v i : Fin 5 → ℝ))).comap Mu)
        fun j : Fin 5 => LinearMap.ker (LinearMap.proj j ∘ₗ Mu))) hRopen ⟨y₁, hy₁R⟩
  have hspan : ∀ v : Fin 4 → Fin 5 → ℝ, Submodule.span ℝ (Set.range v) ≠ ⊤ := fun v h => by
    have hle := finrank_range_le_card (R := ℝ) v
    rw [Set.finrank, h, finrank_top] at hle
    simp at hle
  have hgenL : IsGenericFor SL z := fun v hv =>
    hzW (Sum.inl fun i => ⟨v i, hv i⟩) (hspan v)
  have hgenK : IsGenericFor SK (Mu z) := fun v hv =>
    hzW (Sum.inr (Sum.inl fun i => ⟨v i, hv i⟩)) fun h => hspan v <| by
      rw [← Submodule.map_comap_eq_of_surjective hMu (Submodule.span ℝ (Set.range v))]
      exact (congrArg (Submodule.map Mu) h).trans
        ((Submodule.map_top Mu).trans (LinearMap.range_eq_top.2 hMu))
  have hMz : M z ∈ coneOn (baseFaces K) := hM z hzR ▸ hG'mem (hιcone _ hzR.1).1
  have hMupos : ∀ j, 0 < Mu z j := fun j => by
    refine (hMz.1 (u.vertex j)).lt_of_ne' fun h => ?_
    refine hzW (Sum.inr (Sum.inr j)) (fun htop => ?_) h
    obtain ⟨a, ha⟩ := hMu (Pi.single j 1)
    have := LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) a
    simp [LinearMap.comp_apply, ha] at this
  have hGM : G (M z) = ι z := hM z hzR ▸ hG'G (hιcone _ hzR.1).1
  -- the two degrees
  have hmemK : ∀ s ∈ c.support, ∀ i, p (s i) ∘ u.vertex ∈ SK := fun s hs i =>
    Or.inl ⟨s i, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩, rfl⟩
  have hmemL : ∀ s ∈ c.support, ∀ i, q (s i) ∘ t.vertex ∈ SL := fun s hs i =>
    Or.inl ⟨s i, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩, rfl⟩
  have hdegK := hc.degreeSum_carried hcA hdim (isLowerSet_baseFaces K) hφ₀ hps huv hgenK hMupos
    hmemK fun v => Or.inr ⟨v, rfl⟩
  have hdegL := hc.degreeSum_carried hcB hdim' (isLowerSet_baseFaces L) (φ := ψ ∘ r)
    (fun x => hψ (r x)) hqs htv hgenL hzR.1 hmemL fun v => Or.inr ⟨v, rfl⟩
  rw [hc₀, show topChain o u.vertex = (o.sign u : ℤ) by
    simpa using topChain_vertex_comp o u 1] at hdegK
  have hσ : ∀ s ∈ c.support, degreeAt z (rowsAt (fun x => q x ∘ t.vertex) s) =
      (o.sign u : ℤ) * (o'.sign t : ℤ) *
        degreeAt (Mu z) (rowsAt (fun x => p x ∘ u.vertex) s) := by
    intro s hs
    have hinj := hc.injective_of_mem_support hs
    have h := degreeAt_rowsAt_eq (p := p) (s := s) hdim hdim' he hg
      (hc.biUnion_car_mem hcA hs) (hc.biUnion_car_mem hcB hs)
      (fun i => closedSimplex_mono (Finset.subset_biUnion_of_mem (fun i => carrier (s i))
        (Finset.mem_univ i)) (hps s hs i))
      (fun i => closedSimplex_mono (Finset.subset_biUnion_of_mem (fun i => (carrier ∘ r) (s i))
        (Finset.mem_univ i)) (hqs s hs i))
      (affine_on_simplex hinj g.toFun p (hlin _ (hc.image_mem s hs)))
      (u := u) (t := t) (fun v hv => hout v (hu ▸ hv) z) hMupos (hι0 z)
      (fun j => (hι z j).symm ▸ hzR.1 j) hGM (hM z hzR) hgenK
      (by rwa [show ι z ∘ t.vertex = z from funext (hι z)]) (hmemK s hs) (hmemL s hs)
    rw [show ι z ∘ t.vertex = z from funext (hι z)] at h
    exact h
  have hN : degreeSum c (fun x => q x ∘ t.vertex) z =
      (o.sign u : ℤ) * (o'.sign t : ℤ) * degreeSum c (fun x => p x ∘ u.vertex) (Mu z) := by
    simp only [degreeSum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => by rw [hσ s hs]; ring
  rw [hdegL, hdegK] at hN
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (Nat.factorial_ne_zero (4 + 1))) ?_
  rw [hN]
  have hsq : (o.sign u : ℤ) * o.sign u = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  linear_combination ((Nat.factorial (4 + 1) : ℤ) * (o'.sign t : ℤ)) * hsq

end DouglasReutter.SingularPachner
