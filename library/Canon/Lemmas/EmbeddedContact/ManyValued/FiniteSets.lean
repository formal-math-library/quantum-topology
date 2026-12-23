/-
Finite sets over a punctured disc that are locally the values of continuous functions.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PuncturedCover

/-!
# Continuous families of finite sets

Let finitely many points lie over each point of a space, locally the values of continuous functions
that are different everywhere. These sets form a covering. Over a punctured disc they are the values
of finitely many functions of roots of the variable.

## Main results

* `EmbeddedContact.exists_eventuallyEq`: a continuous choice of a value is locally one of the
  functions.
* `EmbeddedContact.exists_tendsto_of_finite`: a limit in a finite set.
* `EmbeddedContact.isCoveringMapOn_fst`: the covering.
* `EmbeddedContact.exists_root_functions`: the functions over a punctured disc.
-/

open Filter Function Set Topology
open StableMappingClass.Moduli

noncomputable section

namespace EmbeddedContact

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Finite ι]

/-- A continuous function with values among those of finitely many different ones is locally one of
them. -/
theorem exists_eventuallyEq {ψ : ι → X → Y} {f : X → Y} {x : X} (hψ : ∀ j, ContinuousAt (ψ j) x)
    (hi : Injective fun j => ψ j x) (hf : ContinuousAt f x) (h : ∀ᶠ x' in 𝓝 x, ∃ j, ψ j x' = f x') :
    ∃ j, f =ᶠ[𝓝 x] ψ j := by
  obtain ⟨j, hj⟩ := h.self_of_nhds
  have h1 : ∀ᶠ x' in 𝓝 x, ∀ i, i ≠ j → ψ i x' ≠ f x' := eventually_all.2 fun i => by
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    · exact (((hψ i).ne_iff_eventually_ne hf).1 fun h => hij (hi (h.trans hj.symm))).mono
        fun _ h _ => h
  refine ⟨j, ?_⟩
  filter_upwards [h, h1] with x' ⟨i, hi⟩ h2
  by_cases hij : i = j
  · rw [← hi, hij]
  · exact absurd hi (h2 i hij)

omit [Finite ι] in
/-- If a continuous function on connected sets tends to a finite set, it tends to one of its
points. -/
theorem exists_tendsto_of_finite {l : Filter X} [l.NeBot] {Z : Set Y} (hZ : Z.Finite) {f : X → Y}
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t ∧ ContinuousOn f t)
    (hf : Tendsto f l (𝓝ˢ Z)) : ∃ z ∈ Z, Tendsto f l (𝓝 z) := by
  obtain ⟨U, hU, hUZ⟩ := hZ.t2_separation
  have h1 : ⋃ z ∈ Z, U z ∈ 𝓝ˢ Z := (isOpen_biUnion fun z _ => (hU z).2).mem_nhdsSet.2
    fun z hz => mem_biUnion hz (hU z).1
  obtain ⟨t, ht, htU, htc, hft⟩ := hl _ (hf h1)
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem ht
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htU hx)
  set V := ⋃ w ∈ Z \ {z}, U w
  have hV : IsOpen V := isOpen_biUnion fun w _ => (hU w).2
  have hd : Disjoint (U z) V := disjoint_iUnion₂_right.2 fun w hw => hUZ hz hw.1 (Ne.symm hw.2)
  have h2 : f '' t ⊆ U z := by
    refine (htc.image f hft).subset_left_of_subset_union (hU z).2 hV hd ?_ ⟨f x, ⟨x, hx, rfl⟩, hxz⟩
    rintro _ ⟨x', hx', rfl⟩
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (htU hx')
    by_cases h : w = z
    · exact .inl (h ▸ hxw)
    · exact .inr (mem_biUnion ⟨hw, h⟩ hxw)
  refine ⟨z, hz, tendsto_def.2 fun N hN => ?_⟩
  have h3 : interior N ∪ V ∈ 𝓝ˢ Z := (isOpen_interior.union hV).mem_nhdsSet.2 fun w hw => by
    by_cases h : w = z
    · exact .inl (h ▸ mem_interior_iff_mem_nhds.2 hN)
    · exact .inr (mem_biUnion ⟨hw, h⟩ (hU w).1)
  filter_upwards [hf h3, ht] with x h4 h5
  exact interior_subset (s := N) (h4.resolve_right fun h => disjoint_left.1 hd
    (h2 ⟨x, h5, rfl⟩) h)

/-- The finite sets form a covering. -/
theorem isCoveringMapOn_fst {S : Set (X × Y)} {U : Set X} (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧
    ∃ φ : ι → X → Y, (∀ j, ContinuousOn (φ j) V) ∧ ∀ x' ∈ V, Injective (fun j => φ j x') ∧
      ∀ z, (x', z) ∈ S ↔ ∃ j, φ j x' = z) : IsCoveringMapOn (fun e : S => e.1.1) U := by
  intro x hx
  obtain ⟨V, hV, hxV, φ, hφ, hφS⟩ := h x hx
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hidx : ∀ e : (fun e : S => e.1.1) ⁻¹' V, ∃ j, φ j e.1.1.1 = e.1.1.2 := fun e =>
    ((hφS _ e.2).2 _).1 e.1.2
  choose idx hidx using hidx
  have hc : Continuous idx := (IsLocallyConstant.iff_eventually_eq idx).2 (fun e => by
    obtain ⟨j, hj⟩ := exists_eventuallyEq
      (ψ := fun j (e : (fun e : S => e.1.1) ⁻¹' V) => φ j e.1.1.1)
      (f := fun e => e.1.1.2) (x := e) (fun j => ((hφ j).comp_continuous (by fun_prop)
        fun e => e.2).continuousAt) (hφS _ e.2).1 (by fun_prop) (.of_forall fun e => ⟨_, hidx e⟩)
    have h1 : ∀ᶠ e' in 𝓝 e, idx e' = j := by
      filter_upwards [hj] with e' he'
      exact (hφS _ e'.2).1 ((hidx e').trans he')
    filter_upwards [h1] with e' he'
    rw [he', h1.self_of_nhds]) |>.continuous
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι) ⟨this, V, hxV, hV,
    hV.preimage (by fun_prop),
    { toFun := fun e => (⟨e.1.1.1, e.2⟩, idx e)
      invFun := fun q => ⟨⟨(q.1, φ q.2 q.1), ((hφS _ q.1.2).2 _).2 ⟨q.2, rfl⟩⟩, q.1.2⟩
      left_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext rfl (hidx e)))
      right_inv := fun q => Prod.ext rfl ((hφS _ q.1.2).1 (hidx _))
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_prod_of_discrete_right.2 fun j =>
        ((continuous_subtype_val.prodMk ((hφ j).comp_continuous continuous_subtype_val
          Subtype.prop)).subtype_mk _).subtype_mk _ }, fun e => rfl⟩

/-- **Finite sets over a punctured disc** are the values of finitely many functions of roots of the
variable. -/
theorem exists_root_functions {S : Set (ℂ × Y)} {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ ring 0 r, ∃ V,
    IsOpen V ∧ x ∈ V ∧ ∃ φ : ι → ℂ → Y, (∀ j, ContinuousOn (φ j) V) ∧ ∀ x' ∈ V,
      Injective (fun j => φ j x') ∧ ∀ z, (x', z) ∈ S ↔ ∃ j, φ j x' = z) :
    ∃ (l : ℕ) (d : Fin l → ℕ) (f : Fin l → ℂ → Y),
      (∀ j, 0 < d j ∧ ContinuousOn (f j) {t | t ^ d j ∈ ring 0 r} ∧
        ∀ t, t ^ d j ∈ ring 0 r → (t ^ d j, f j t) ∈ S) ∧
      InjOn (fun q : Fin l × ℂ => (q.2 ^ d q.1, f q.1 q.2)) {q | q.2 ^ d q.1 ∈ ring 0 r} ∧
      ∀ x ∈ ring 0 r, ∀ z, (x, z) ∈ S → ∃ j t, t ^ d j = x ∧ f j t = z := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun q => q.1.elim0, fun x _ z hz =>
      (hS.false ⟨_, hz⟩).elim⟩
  obtain ⟨l, d, Φ, hd, hp, hc, hi, -, hdisj, hU⟩ := exists_power_parametrisation le_rfl hr
    (isCoveringMapOn_fst h) fun x hx => by
      obtain ⟨V, -, hxV, φ, -, hφS⟩ := h x hx
      refine ((finite_range fun j => (x, φ j x)).preimage Subtype.val_injective.injOn).subset ?_
      rintro ⟨⟨x', z⟩, hz⟩ (rfl : x' = x)
      obtain ⟨j, rfl⟩ := ((hφS _ hxV).2 z).1 hz
      exact ⟨j, rfl⟩
  have hΦ : ∀ j t, t ^ d j ∈ ring 0 r → (t ^ d j, (Φ j t).1.2) = (Φ j t).1 := fun j t ht =>
    Prod.ext (hp j t ht).symm rfl
  refine ⟨l, d, fun j t => (Φ j t).1.2, fun j => ⟨hd j, ?_, fun t ht => hΦ j t ht ▸ (Φ j t).2⟩,
    fun ⟨j, t⟩ ht ⟨j', t'⟩ ht' h => ?_, fun x hx z hz => ?_⟩
  · exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn (hc j)
  · have h1 : Φ j t = Φ j' t' := Subtype.ext ((hΦ j t ht).symm.trans (h.trans (hΦ j' t' ht')))
    obtain rfl | hne := eq_or_ne j j'
    · exact Prod.ext rfl (hi j ht ht' h1)
    · exact (disjoint_left.1 (hdisj hne) ⟨t, ht, rfl⟩ ⟨t', ht', h1.symm⟩).elim
  · have h1 : (⟨(x, z), hz⟩ : S) ∈ ⋃ j, Φ j '' {t | t ^ d j ∈ ring 0 r} := hU ▸ hx
    obtain ⟨j, t, ht, he⟩ := mem_iUnion.1 h1
    exact ⟨j, t, (hp j t ht).symm.trans (congrArg (·.1.1) he), congrArg (·.1.2) he⟩

end EmbeddedContact
