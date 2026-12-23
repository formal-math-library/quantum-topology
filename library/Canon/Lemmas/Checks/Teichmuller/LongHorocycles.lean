/-
On the sphere with three punctures some decoration gives no edge a positive signed length.
-/
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Teichmuller.HorocycleScaling
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.MappingClassMap
import Canon.Models.InvarianceOfDomain.Final

/-!
# Long horocycles on the sphere with three punctures

The Teichmüller space of the sphere with three punctures is a point, and its ideal triangulations
have finitely many patterns of sides.  So the signed lengths of all their edges are bounded at a
decoration with equal horocycles, and at longer horocycles none is positive.

## Main results

* `Checks.LongHorocycles.subsingleton_finiteAreaSpace`: the Teichmüller space is a point.
* `Checks.LongHorocycles.exists_forall_signedLength_nonpos`: no edge has positive signed length.
* `Checks.LongHorocycles.exists_not_continuous_contDiffOn`: smoothness where all lambda lengths
  exceed `1` does not give continuity.
-/

open Set Function Topology Teichmuller Teichmuller.DecoratedSpace
open scoped ContDiff

noncomputable section

namespace Checks.LongHorocycles

variable {S Sbar F E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- Two ideal triangulations with the same sides differ by a homeomorphism of the surface. -/
theorem exists_homeomorph_of_side_eq {T T' : Surface.IdealTriangulation S F E}
    (h : T.side = T'.side) : ∃ m : S ≃ₜ S, ∀ e, m '' T.edgeSet e = T'.edgeSet e := by
  obtain ⟨side, h1, h2, h3, Φ⟩ := T
  obtain ⟨side', h1', h2', h3', Φ'⟩ := T'
  obtain rfl : side = side' := h
  refine ⟨Φ.symm.trans Φ', fun e => Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨f, k, x, hf, hx, rfl⟩, rfl⟩
    exact ⟨f, k, x, hf, hx, by simp [Surface.IdealTriangulation.faceMap]⟩
  · rintro _ ⟨f, k, x, hf, hx, rfl⟩
    exact ⟨_, ⟨f, k, x, hf, hx, rfl⟩, by simp [Surface.IdealTriangulation.faceMap]⟩

/-- **The Teichmüller space of the sphere with three punctures is a point.** -/
theorem subsingleton_finiteAreaSpace (hS : Surface.IsPuncturedSurface ι 0 3)
    (T : Surface.IdealTriangulation S F E) : Subsingleton (FiniteAreaSpace S) := by
  obtain ⟨hfin, -, -, Ψ, -⟩ := exists_homeomorph_lambdaLength hS T
  obtain ⟨-, h1, h2⟩ := T.card_data_of_isOfType hS.isOfType
  have hE : Nat.card E = 3 := by omega
  have hP : Nat.card (Puncture ι) = 3 := hS.2.2.2
  have := Nat.finite_of_card_ne_zero (α := Puncture ι) (by omega)
  let e₁ : Puncture ι ≃ Fin 3 := (Finite.equivFin _).trans (finCongr hP)
  let e₂ : E ≃ Fin 3 := (Finite.equivFin _).trans (finCongr hE)
  have hind : IsInducing fun x : DecoratedSpace ι => (x.forget, x.horocycleLength) := ⟨rfl⟩
  let d : FiniteAreaSpace S → (Fin 3 → ℝ) → DecoratedSpace ι := fun z v =>
    ⟨z, fun q => ⟨Real.exp (v (e₁ q)), Real.exp_pos _⟩⟩
  let f : FiniteAreaSpace S → (Fin 3 → ℝ) → Fin 3 → ℝ := fun z v i =>
    Real.log (Ψ (d z v) (e₂.symm i) : ℝ)
  have hf : ∀ {z v z' v'}, f z v = f z' v' → d z v = d z' v' := fun {z v z' v'} h =>
    Ψ.injective (funext fun e => Subtype.ext (Real.log_injOn_pos (Ψ _ e).2 (Ψ _ e).2 (by
      simpa [f] using congrFun h (e₂ e))))
  have hsurj : ∀ w, ∃ z, w ∈ range (f z) := fun w => by
    set x := Ψ.symm fun e => ⟨Real.exp (w (e₂ e)), Real.exp_pos _⟩ with hx
    have hd : d x.forget (fun i => Real.log (x.horocycleLength (e₁.symm i))) = x :=
      DecoratedSpace.ext rfl (funext fun q => Subtype.ext (by
        simp only [d, Equiv.symm_apply_apply, Real.exp_log (x.horocycleLength q).2]))
    refine ⟨x.forget, fun i => Real.log (x.horocycleLength (e₁.symm i)), funext fun i => ?_⟩
    simp only [f]
    rw [hd, hx, Homeomorph.apply_symm_apply, Equiv.apply_symm_apply, Real.log_exp]
  have hopen : ∀ z, IsOpen (range (f z)) := fun z => by
    refine (InvarianceOfDomain.isOpenMap_of_injective rfl ?_ fun v v' h => ?_).isOpen_range
    · refine continuous_pi fun i => Continuous.log (continuous_subtype_val.comp
        ((continuous_apply _).comp (Ψ.continuous.comp (hind.continuous_iff.2
          (continuous_const.prodMk (continuous_pi fun q => Continuous.subtype_mk
            (Real.continuous_exp.comp (continuous_apply _)) _)))))) fun v => (Ψ _ _).2.ne'
    · have h' := congrArg DecoratedSpace.horocycleLength (hf h)
      exact funext fun i => Real.exp_injective (by
        simpa [d] using congrArg Subtype.val (congrFun h' (e₁.symm i)))
  refine ⟨fun z z' => by_contra fun hne => ?_⟩
  obtain ⟨w, -, ⟨v, hv⟩, hw⟩ := isPreconnected_univ (range (f z))
    (⋃ u ∈ ({z}ᶜ : Set _), range (f u)) (hopen z) (isOpen_biUnion fun u _ => hopen u) (fun w _ => by
      obtain ⟨u, hu⟩ := hsurj w
      by_cases h : u = z
      · exact Or.inl (h ▸ hu)
      · exact Or.inr (mem_biUnion h hu)) ⟨f z 0, trivial, mem_range_self _⟩
    ⟨f z' 0, trivial, mem_biUnion (Ne.symm hne) (mem_range_self _)⟩
  simp only [mem_iUnion] at hw
  obtain ⟨u, hu, v', hv'⟩ := hw
  exact hu (congrArg DecoratedSpace.forget (hf (hv'.trans hv.symm)))

/-- **Long horocycles.**  On the sphere with three punctures there is a decoration at which no edge
of an ideal triangulation has a positive signed length. -/
theorem exists_forall_signedLength_nonpos (hS : Surface.IsPuncturedSurface ι 0 3)
    (T₀ : Surface.IdealTriangulation S F E) :
    ∃ x₀ : DecoratedSpace ι, ∀ (F' E' : Type) (T : Surface.IdealTriangulation S F' E') (e : E'),
      signedLength x₀ (T.edgeSet e) ≤ 0 := by
  classical
  have := subsingleton_finiteAreaSpace hS T₀
  obtain ⟨-, -, -, Ψ, -⟩ := exists_homeomorph_lambdaLength hS T₀
  let z := (Ψ.symm fun _ => ⟨1, one_pos⟩).forget
  let d : {r : ℝ // 0 < r} → DecoratedSpace ι := fun r => ⟨z, fun _ => r⟩
  -- the signed lengths are those of finitely many triangulations
  let t : (Fin 2 → Fin 3 → Fin 3) → Fin 3 → ℝ := fun s e =>
    if h : ∃ T : Surface.IdealTriangulation S (Fin 2) (Fin 3), T.side = s then
      signedLength (d 1) (h.choose.edgeSet e) else 0
  have ht : ∀ (T : Surface.IdealTriangulation S (Fin 2) (Fin 3)) (e : Fin 3),
      signedLength (d 1) (T.edgeSet e) = t T.side e := fun T e => by
    have h : ∃ T' : Surface.IdealTriangulation S (Fin 2) (Fin 3), T'.side = T.side := ⟨T, rfl⟩
    obtain ⟨m, hm⟩ := exists_homeomorph_of_side_eq h.choose_spec.symm
    simp only [t]
    rw [dif_pos h, ← hm, ← signedLength_map_image hS m (d 1)]
    exact congrArg (signedLength · _) (DecoratedSpace.ext (Subsingleton.elim _ _) rfl)
  set B := ∑ s, ∑ e, |t s e|
  refine ⟨d ⟨Real.exp (B / 2), Real.exp_pos _⟩, fun F' E' T e => ?_⟩
  have := T.finite_faces
  have := T.finite_edges
  obtain ⟨-, h1, h2⟩ := T.card_data_of_isOfType hS.isOfType
  let φ : Fin 2 ≃ F' := ((Finite.equivFin _).trans (finCongr (by omega))).symm
  let ψ : Fin 3 ≃ E' := ((Finite.equivFin _).trans (finCongr (by omega))).symm
  obtain ⟨-, hδ, -, -⟩ := exists_homeomorph_lambdaLength hS T
  obtain ⟨a, q₀, q₁, -, -, -, -, hc⟩ := (hδ (d 1) e).1.exists_change
  rw [← (hδ _ e).2 _ (hc (d ⟨Real.exp (B / 2), Real.exp_pos _⟩) rfl)]
  have hB : signedLength (d 1) (T.edgeSet e) ≤ B := by
    rw [← ψ.apply_symm_apply e, ← Surface.IdealTriangulation.reindexBoth_edgeSet T φ ψ, ht]
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun e => |t _ e|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)).trans
        (Finset.single_le_sum (f := fun s => ∑ e, |t s e|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)))
  simp only [d, Real.log_exp]
  have : Real.log ((1 : {r : ℝ // 0 < r}) : ℝ) = 0 := Real.log_one
  linarith

/-- **Smoothness at short horocycles is not enough.**  On the sphere with three punctures a function
that is not continuous can be smooth in the lambda lengths of every ideal triangulation where these
all exceed `1`. -/
theorem exists_not_continuous_contDiffOn (hS : Surface.IsPuncturedSurface ι 0 3)
    (T₀ : Surface.IdealTriangulation S F E) :
    ∃ f : DecoratedSpace ι → ℂ, ¬ Continuous f ∧
      ∀ (F' E' : Type) [Fintype E'] (T : Surface.IdealTriangulation S F' E'),
        ∃ G : (E' → ℝ) → ℂ, ContDiffOn ℝ ∞ G {y | ∀ e, 1 < y e} ∧
          ∀ x, f x = G fun e => Real.exp (signedLength x (T.edgeSet e) / 2) := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_forall_signedLength_nonpos hS T₀
  refine ⟨fun x => if x = x₀ then 1 else 0, fun hc => ?_, fun F' E' _ T => ?_⟩
  · have hind : IsInducing fun x : DecoratedSpace ι => (x.forget, x.horocycleLength) := ⟨rfl⟩
    let p : ℝ → DecoratedSpace ι := fun s => ⟨x₀.forget, fun q =>
      ⟨(x₀.horocycleLength q : ℝ) * Real.exp s, mul_pos (x₀.horocycleLength q).2 s.exp_pos⟩⟩
    have hp : Continuous p := hind.continuous_iff.2 (continuous_const.prodMk
      (continuous_pi fun q => Continuous.subtype_mk (continuous_const.mul Real.continuous_exp) _))
    obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero (hS.2.2.2.trans_ne three_ne_zero)
    have hp0 : p 0 = x₀ := DecoratedSpace.ext rfl (funext fun q => Subtype.ext (by simp [p]))
    have hne : ∀ s, s ≠ 0 → p s ≠ x₀ := fun s hs h => hs (by
      simpa [p, (x₀.horocycleLength ⟨q, hq⟩).2.ne'] using
        congrArg (fun x => (x.horocycleLength ⟨q, hq⟩ : ℝ)) h)
    refine zero_ne_one (α := ℂ) (tendsto_nhds_unique (l := 𝓝[≠] (0 : ℝ))
      (tendsto_const_nhds.congr' ?_)
      (((hc.comp hp).tendsto' 0 1 (by simp [hp0])).mono_left inf_le_left))
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [hne s hs]
  · obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
    refine ⟨fun y => if y = fun e => Real.exp (signedLength x₀ (T.edgeSet e) / 2) then 1 else 0,
      (contDiffOn_const (c := 0)).congr fun y hy => if_neg ?_, fun x => if_congr ?_ rfl rfl⟩
    · rintro rfl
      obtain ⟨-, h1, h2⟩ := T.card_data_of_isOfType hS.isOfType
      obtain ⟨e⟩ : Nonempty E' := (Nat.card_ne_zero.1 (by omega)).1
      exact (hy e).not_ge (Real.exp_le_one_iff.2 (by linarith [hx₀ F' E' T e]))
    · refine ⟨fun h => h ▸ rfl, fun h => Ψ.injective (funext fun e => Subtype.ext ?_)⟩
      rw [hΨ, hΨ]
      exact congrFun h e

end Checks.LongHorocycles
