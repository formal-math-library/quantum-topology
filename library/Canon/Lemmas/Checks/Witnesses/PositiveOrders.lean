import Canon.Lemmas.Checks.Witnesses.BlochClassOrders
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SignCoherence

/-!
# The class of a triangulated hyperbolic manifold as a sum of cross-ratios

The class of a triangulation of the cusp compactification is defined with the tetrahedra in the
order of their vertices, each with the sign of its lift to hyperbolic space.  Neumann and Yang take
the vertices of each tetrahedron in an order that agrees with the orientation and add up the
symbols of the cross-ratios, without signs.  Such orders exist, and every choice of them gives the
same class.

## Main results

* `Checks.PositiveOrders.simplexSign_comp_map`: putting the vertices of an embedded tetrahedron in
  another order multiplies its sign by the sign of the permutation.
* `Checks.PositiveOrders.blochClass_eq_sum_symbol`: the class is the sum of the symbols of the
  cross-ratios for orders of the vertices in which the lifted tetrahedra are positive.
-/

noncomputable section

open TopManifold FiniteTypeFoundations.LocalDegree Set Filter Hyperbolic

namespace Checks.PositiveOrders

/-- The affine map that puts the barycentric coordinates in another order. -/
def permMap (σ : Equiv.Perm (Fin 4)) (u : E3) : E3 := ofBary (bary u ∘ σ)

/-- The barycentric coordinates add up to one. -/
theorem sum_bary (u : E3) : ∑ k, bary u k = 1 := by simp [Fin.sum_univ_succ, bary]

/-- The coordinates in the new order. -/
theorem bary_permMap (σ : Equiv.Perm (Fin 4)) (u : E3) : bary (permMap σ u) = bary u ∘ σ :=
  bary_ofBary ((Equiv.sum_comp σ (bary u)).trans (sum_bary u))

/-- The order is kept by the identity. -/
theorem permMap_one : permMap 1 = id := funext fun v => by
  ext k
  simp [permMap, ofBary, bary]

/-- The maps compose as the permutations do, in the opposite order. -/
theorem permMap_mul (σ τ : Equiv.Perm (Fin 4)) : permMap (σ * τ) = permMap τ ∘ permMap σ := by
  funext u
  rw [Function.comp_apply, permMap, permMap, bary_permMap]
  rfl

/-- **The degree of a change of the order is the sign of the permutation.** -/
theorem carries_permMap (σ : Equiv.Perm (Fin 4)) (u : E3) :
    Carries stdClass ((Equiv.Perm.sign σ : ℤ) • stdClass) (permMap σ) u := by
  have hσ : σ ∈ Submonoid.closure
      (range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction generalizing u with
  | mem σ h =>
    obtain ⟨j, rfl⟩ := h
    rw [Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := j)).ne]
    exact carries_swapMap j u
  | one =>
    rw [permMap_one, map_one, Units.val_one, one_smul]
    exact Carries.self _ u
  | mul σ τ _ _ h h' =>
    rw [permMap_mul, map_mul, Units.val_mul]
    exact carries_comp_degree (h u) (h' _)

/-- The change of the order keeps the open tetrahedron. -/
theorem permMap_mem {σ : Equiv.Perm (Fin 4)} {u : E3} (hu : u ∈ openSimplex) :
    permMap σ u ∈ openSimplex :=
  mem_openSimplex_iff.2 fun k => by
    rw [bary_permMap]
    exact mem_openSimplex_iff.1 hu (σ k)

/-- **Another order of the vertices multiplies the sign of an embedded tetrahedron by the sign of
the permutation.** -/
theorem simplexSign_comp_map {L : stdSimplex ℝ (Fin 4) → E3}
    (hc : ContinuousOn (simplexMap L) openSimplex) (hi : InjOn (simplexMap L) openSimplex)
    (σ : Equiv.Perm (Fin 4)) :
    simplexSign (fun x => L (stdSimplex.map σ x)) = Equiv.Perm.sign σ * simplexSign L := by
  have he : EqOn (simplexMap fun x => L (stdSimplex.map σ x)) (simplexMap L ∘ permMap σ⁻¹)
      openSimplex := fun u hu => by
    have e : stdSimplex.map σ (openSimplex.toStdSimplex ⟨u, hu⟩) =
        openSimplex.toStdSimplex ⟨permMap σ⁻¹ u, permMap_mem hu⟩ := by
      refine Subtype.ext (funext fun k => ?_)
      obtain ⟨j, rfl⟩ := σ.surjective k
      refine (stdSimplex.map_apply_of_injOn (s := univ) (a := j) σ.injective.injOn (subset_univ _)
        (mem_univ j)).trans ?_
      show bary u j = bary (permMap σ⁻¹ u) (σ j)
      simp [bary_permMap]
    rw [Function.comp_apply, simplexMap, dif_pos hu, simplexMap, dif_pos (permMap_mem hu), e]
  have hp : Continuous (permMap σ⁻¹) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    refine (continuous_apply _).comp (continuous_pi (Fin.cases ?_ fun i => ?_))
    · simp only [bary, Fin.cons_zero]; fun_prop
    · simp only [bary, Fin.cons_succ]; fun_prop
  have hinj : Function.Injective (permMap σ⁻¹) := Function.LeftInverse.injective
    (g := permMap σ) fun u => by
      rw [← Function.comp_apply (f := permMap σ), ← permMap_mul, inv_mul_cancel, permMap_one]; rfl
  obtain ⟨hs, h⟩ := carries_simplexSign hc hi
  obtain ⟨hs', h'⟩ := carries_simplexSign (σ := fun x => L (stdSimplex.map σ x))
    ((hc.comp hp.continuousOn fun u hu => permMap_mem hu).congr he)
    (fun u hu v hv e => hinj (hi (permMap_mem hu) (permMap_mem hv) (by
      rw [← Function.comp_apply (f := simplexMap L), ← he hu, e, he hv]; rfl)))
  obtain ⟨u, hu⟩ : openSimplex.Nonempty := ⟨!₂[1 / 4, 1 / 4, 1 / 4], by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp
    · simp [Fin.sum_univ_three]; norm_num⟩
  rw [← Equiv.Perm.sign_inv]
  refine degree_unique hs' ?_ (h' u hu) ((carries_comp_degree (carries_permMap σ⁻¹ u)
    (h _ (permMap_mem hu))).congr ?_)
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ⁻¹) with e | e <;> rcases hs with e' | e' <;>
      simp [e, e']
  · exact eventually_of_mem (isOpen_openSimplex.mem_nhds hu) he.symm

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : OrderedGluing}
  {f : K.Space ≃ₜ CuspCompactification Γ}

/-- The lift of a tetrahedron of a triangulation is embedded on its interior. -/
theorem continuousOn_injOn_lift (D : IdealizationData Γ K f) (t : Fin K.numTet) :
    ContinuousOn (simplexMap fun x => (D.lift t x).coordinates) openSimplex ∧
      InjOn (simplexMap fun x => (D.lift t x).coordinates) openSimplex := by
  let A : AdmissibleData Γ := ⟨K, f, D⟩
  have heq : ∀ u ∈ openSimplex,
      simplexMap (fun x => (D.lift t x).coordinates) u = A.coordLift t u :=
    fun u hu => by rw [simplexMap, dif_pos hu, AdmissibleData.coordLift, simplexRetract_of_mem hu]
  refine ⟨ContinuousOn.congr (fun u hu => (A.continuousAt_coordLift t
    (show (0 : Fin 4) ≠ 1 by decide) (simplexRetract_pos hu 0).ne'
      (simplexRetract_pos hu 1).ne').continuousWithinAt) heq, fun u hu v hv h => ?_⟩
  rw [heq u hu, heq v hv] at h
  have e : K.toSpace t (simplexRetract u) = K.toSpace t (simplexRetract v) := by
    apply f.injective
    rw [← D.lift_spec t _ (simplexRetract_ne_vertex hu),
      ← D.lift_spec t _ (simplexRetract_ne_vertex hv)]
    exact congrArg (fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint p))
      (coordinates_injective h)
  have e' := (OrderedGluing.eq_of_toSpace_eq_of_pos (simplexRetract_pos hu) e).2
  ext k
  have := congrArg (fun z : stdSimplex ℝ (Fin 4) => z k.succ) e'
  simp only [simplexRetract_apply fun k => (mem_openSimplex_iff.1 hu k).le,
    simplexRetract_apply fun k => (mem_openSimplex_iff.1 hv k).le, bary, Fin.cons_succ] at this
  exact this.symm

/-- **The Bloch invariant.**  Let the vertices of each tetrahedron be taken in an order in which its
lift to hyperbolic space is positive.  Then the class is `∑ [zⱼ]`, where `zⱼ` is the cross-ratio of
the points at infinity of the `j`-th tetrahedron in that order. -/
theorem blochClass_eq_sum_symbol (D : IdealizationData Γ K f)
    (σ : Fin K.numTet → Equiv.Perm (Fin 4))
    (hσ : ∀ t, simplexSign (fun x => (D.lift t (stdSimplex.map (σ t) x)).coordinates) = 1) :
    D.blochClass = ∑ t, PreBloch.Group.symbol (PreBloch.shape (D.point t ∘ σ t)
      ((D.distinct t).comp (σ t).injective)) :=
  Finset.sum_congr rfl fun t _ => by
    obtain ⟨hc, hi⟩ := continuousOn_injOn_lift D t
    have h := (simplexSign_comp_map hc hi (σ t)).symm.trans (hσ t)
    rw [BlochClassOrders.symbol_shape_comp_perm, signedSymbol, Int.eq_of_mul_eq_one h]
    rfl

/-- Such an order of the vertices exists for each tetrahedron. -/
theorem exists_simplexSign_eq_one (D : IdealizationData Γ K f) (t : Fin K.numTet) :
    ∃ σ : Equiv.Perm (Fin 4),
      simplexSign (fun x => (D.lift t (stdSimplex.map σ x)).coordinates) = 1 := by
  obtain ⟨hc, hi⟩ := continuousOn_injOn_lift D t
  rcases (carries_simplexSign hc hi).1 with h | h
  · exact ⟨1, by rw [simplexSign_comp_map hc hi, h]; rfl⟩
  · exact ⟨Equiv.swap 0 1, by
      rw [simplexSign_comp_map hc hi, h, Equiv.Perm.sign_swap (by decide)]; rfl⟩

end Checks.PositiveOrders

end
