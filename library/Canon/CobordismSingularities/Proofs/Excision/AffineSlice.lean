import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Slices of fibrewise submanifolds by affine subspaces

Let a linear map be onto on the tangent spaces of the members of a fibrewise submanifold at the
points of an affine subspace, and let near these points the zeros of the map on the submanifold
lie in the affine subspace.  Then the submanifold meets the subspace in a fibrewise submanifold,
whose codimension is the rank of the map, tangent to the vectors of the subspace that are tangent.

This reads off a factor of a product: of the product of a manifold with a sphere in spare
coordinates the subspace through one point of the sphere cuts out the manifold.

## Main results

* `CobordismSingularities.Excision.isFibrewiseSubmanifold_affineSlice`.
-/

open Set Filter Module Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Excision

universe u

variable {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P] {d d' : ℕ} {S : Set (F × P)}

/-- A fibrewise submanifold, a linear map `τ` of which is onto on the tangent spaces over the
affine subspace `a + range ι` and whose zeros there lie in this subspace, meets it in a fibrewise
submanifold, tangent to the vectors carried to tangent vectors, and the tangent vectors killed
by `τ` are tangent to the subspace. -/
theorem isFibrewiseSubmanifold_affineSlice (hS : IsFibrewiseSubmanifold d S) (a : F)
    (ι : E →L[ℝ] F) (r : F →L[ℝ] E) (hr : ∀ e, r (ι e) = e) (τ : F →L[ℝ] G) (hτa : τ a = 0)
    (hτι : ∀ e, τ (ι e) = 0) {U : Set (F × P)} (hU : IsOpen U)
    (hUS : ∀ q ∈ S, q ∈ U → τ q.1 = 0 → a + ι (r (q.1 - a)) = q.1)
    (hmem : ∀ e s, (a + ι e, s) ∈ S → (a + ι e, s) ∈ U)
    (hτT : ∀ e s, (a + ι e, s) ∈ S → ∀ w, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {x | (x, s) ∈ S} (a + ι e)), τ v = w)
    (hd : d' + finrank ℝ G = d) :
    IsFibrewiseSubmanifold d' {q : E × P | (a + ι q.1, q.2) ∈ S} ∧
      ∀ e s, (a + ι e, s) ∈ S →
        Submodule.span ℝ (tangentConeAt ℝ {x | (a + ι x, s) ∈ S} e) =
          (Submodule.span ℝ (tangentConeAt ℝ {x | (x, s) ∈ S} (a + ι e))).comap
            ι.toLinearMap ∧
        ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, s) ∈ S} (a + ι e)),
          τ v = 0 → ι (r v) = v := by
  set S' : Set (E × P) := {q : E × P | (a + ι q.1, q.2) ∈ S} with hS'
  suffices key : ∀ e₀ s₀, (a + ι e₀, s₀) ∈ S →
      ∃ (T' : Submodule ℝ E) (π' : E →L[ℝ] T') (O' : Set (T' × P)) (W' : Set (E × P))
        (σ' : T' × P → E),
        T' = (Submodule.span ℝ (tangentConeAt ℝ {x | (x, s₀) ∈ S} (a + ι e₀))).comap
            ι.toLinearMap ∧ finrank ℝ T' = d' ∧ (∀ x : T', π' x = x) ∧ IsOpen O' ∧ IsOpen W' ∧
          (e₀, s₀) ∈ W' ∧ IsSmoothAlongFibres σ' O' ∧
          (∀ x ∈ O', (σ' x, x.2) ∈ S' ∧ π' (σ' x) = x.1) ∧
          (∀ q ∈ W', q ∈ S' → (π' q.1, q.2) ∈ O' ∧ σ' (π' q.1, q.2) = q.1) ∧
          (∀ v : T', fibreDeriv σ' (π' e₀, s₀) v = (v : E)) ∧
          ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, s₀) ∈ S} (a + ι e₀)),
            τ v = 0 → ι (r v) = v by
    refine ⟨?_, fun e s hes ↦ ?_⟩
    · rintro ⟨e, s⟩ hp
      obtain ⟨T', π', O', W', σ', -, hdim, hπ', hO', hW', hpW, hσ', hval, huniq, -, -⟩ := key e s hp
      have hsec : ∀ x ∈ O', π' (σ' x) = x.1 := fun x hx ↦ (hval x hx).2
      obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (hπ := hπ') (hO := hO') (hσ := hσ')
        (hsec := hsec)
      refine ⟨(graphChart T' π' hπ' O' hO' σ' hσ' hsec).restrOpen W' hW', T',
        ⟨(huniq _ hpW hp).1, hpW⟩, hdim, fun _ _ ↦ rfl, hs.mono inter_subset_left,
        hs'.mono inter_subset_left, fun q hq ↦ Iff.trans ⟨fun hqS ↦ (huniq q hq.2 hqS).2,
          fun hq' ↦ (Prod.ext hq'.symm rfl : q = (σ' (π' q.1, q.2), q.2)) ▸ (hval _ hq.1).1⟩
          (graphChart_mem_iff (hπ := hπ') (hO := hO') (hσ := hσ') (hsec := hsec) hq.1).symm⟩
    · obtain ⟨T', π', O', W', σ', hT', -, hπ', hO', hW', hpW, hσ', hval, huniq, hD, hker⟩ :=
        key e s hes
      refine ⟨(span_tangentConeAt_of_graph (S := S') π' hπ' hO' hW' hσ' hval huniq hpW hes).trans
        ?_, hker⟩
      rw [← hT']
      ext v
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (hD w).symm ▸ w.2, fun hv ↦ ⟨⟨v, hv⟩, hD ⟨v, hv⟩⟩⟩
  intro e₀ s₀ hp
  set p : F := a + ι e₀
  set T := Submodule.span ℝ (tangentConeAt ℝ {x | (x, s₀) ∈ S} p)
  obtain ⟨π, hπ, hπτ⟩ := exists_projection_preserving T τ (hτT e₀ s₀ hp)
  obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ :=
    hS.exists_graph (p := (p, s₀)) hp (T := T) rfl π hπ
  obtain ⟨hpO, hpσ⟩ := huniq (p, s₀) hpW hp
  have hτσ : ∀ x ∈ O, τ (σ x) = τ (x.1 : F) := fun x hx ↦ by
    rw [← hπτ (σ x), (hval x hx).2]
  have hτp : τ p = 0 := by simp [p, hτa, hτι]
  have hσd : ∀ y : T, y = π p →
      HasFDerivAt (fun x : T ↦ σ (x, s₀)) (fibreDeriv σ (π p, s₀)) y := by
    rintro y rfl
    exact hσ.hasFDerivAt hpO
  -- the derivative of the section at the point fixes the tangent space
  have hDT : ∀ v : T, fibreDeriv σ (π p, s₀) v = (v : F) := fun v ↦ by
    have h₁ : π (fibreDeriv σ (π p, s₀) v) = v := IsSmoothAlongFibres.fibreDeriv_section hO hσ π
      (ι := ContinuousLinearMap.id ℝ T) (fun x hx ↦ (hval x hx).2) hpO v
    have h₂ : fibreDeriv σ (π p, s₀) v ∈ T :=
      (span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq hpW hp).ge ⟨v, rfl⟩
    exact (congrArg Subtype.val (hπ ⟨_, h₂⟩)).symm.trans (congrArg Subtype.val h₁)
  -- so its vectors killed by `τ` are in the range of `ι`
  have hker : ∀ v : T, τ (v : F) = 0 → ι (r (v : F)) = v := fun v hv ↦ by
    have hc : Continuous fun t : ℝ ↦ (π p + t • v, s₀) := by fun_prop
    have h₀ : (π p + (0 : ℝ) • v, s₀) = (π p, s₀) := by simp
    have hopen : ∀ᶠ t in 𝓝 (0 : ℝ),
        (π p + t • v, s₀) ∈ O ∧ (σ (π p + t • v, s₀), s₀) ∈ U := by
      refine (hc.continuousAt.eventually_mem (hO.mem_nhds (h₀.symm ▸ hpO))).and ?_
      refine ((ContinuousAt.prodMk ?_ continuousAt_const).eventually_mem
        (hU.mem_nhds (by rw [h₀, hpσ]; exact hmem e₀ s₀ hp)))
      exact ContinuousAt.comp (g := σ) (hσ.continuousOn.continuousAt
        (hO.mem_nhds (h₀.symm ▸ hpO))) hc.continuousAt
    let N : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - ι.comp r
    have hg : HasDerivAt (fun t : ℝ ↦ σ (π p + t • v, s₀)) (v : F) 0 := by
      have h := (hσd (π p + id (0 : ℝ) • v) (by simp)).comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (π p))
      simpa [hDT, Function.comp_def] using h
    have hz : HasDerivAt (fun t : ℝ ↦ N (σ (π p + t • v, s₀) - a)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq (hopen.mono fun t ht ↦ ?_)
      have hτ : τ (σ (π p + t • v, s₀)) = 0 := by
        rw [hτσ _ ht.1]
        simp [hπτ, hτp, hv]
      have h := hUS _ (hval _ ht.1).1 ht.2 hτ
      show N _ = 0
      simp only [N, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
      rw [sub_eq_zero]
      exact (eq_sub_of_add_eq' h).symm
    have hu := ((N.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg.sub_const a)).unique hz)
    simpa [N, sub_eq_zero, eq_comm (a := (v : F))] using hu
  let T' : Submodule ℝ E := T.comap ι.toLinearMap
  let j : T' →L[ℝ] T := (ι.comp T'.subtypeL).codRestrict T fun x ↦ x.2
  have hπι : ∀ e : E, ι (r (π (ι e) : F)) = π (ι e) := fun e ↦
    hker _ ((hπτ _).trans (hτι e))
  let π' : E →L[ℝ] T' := (r.comp (T.subtypeL.comp (π.comp ι))).codRestrict T' fun e ↦ by
    show ι (r (π (ι e) : F)) ∈ T
    rw [hπι]
    exact (π (ι e)).2
  have hjπ : ∀ e, j (π' e) = π (ι e) := fun e ↦ Subtype.ext (hπι e)
  have hπ' : ∀ x : T', π' x = x := fun x ↦ Subtype.ext (by
    show r (π (ι (x : E)) : F) = x
    rw [show π (ι (x : E)) = ⟨ι x, x.2⟩ from hπ ⟨ι x, x.2⟩, hr])
  let c : T := π a
  have hτc : τ (c : F) = 0 := (hπτ a).trans hτa
  have hπc : π p = c + j (π' e₀) := by rw [hjπ]; exact map_add π a (ι e₀)
  -- the section of the slice
  let f : T' × P → T × P := fun x ↦ (c + j x.1, x.2)
  have hf : Continuous f := by fun_prop
  let σ' : T' × P → E := fun x ↦ r (σ (f x) - a)
  have hτσ' : ∀ x, f x ∈ O → τ (σ (f x)) = 0 := fun x hx ↦ by
    have hx' : τ (ι (x.1 : E)) = 0 := hτι _
    rw [hτσ _ hx]
    show τ ((c : F) + ι (x.1 : E)) = 0
    rw [map_add, hτc, hx', add_zero]
  let O' : Set (T' × P) := f ⁻¹' O ∩ (fun x ↦ (σ (f x), x.2)) ⁻¹' U
  let W' : Set (E × P) := (fun q ↦ (a + ι q.1, q.2)) ⁻¹' (W ∩ U)
  have hσf : IsSmoothAlongFibres (fun x : T' × P ↦ σ (c + j x.1, x.2)) (f ⁻¹' O) :=
    hσ.comp ((IsSmoothAlongFibres.of_contDiff (g := fun y : T' ↦ c + j y)
      (contDiff_const.add j.contDiff)).mono (subset_univ _)) (hO.preimage hf) hO fun x hx ↦ hx
  have hO' : IsOpen O' :=
    (hσf.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage
      (hO.preimage hf) hU
  have hvalσ : ∀ x ∈ O', a + ι (σ' x) = σ (f x) := fun x hx ↦
    hUS _ (hval _ hx.1).1 hx.2 (hτσ' x hx.1)
  refine ⟨T', π', O', W', σ', rfl, ?_, hπ', hO', (hW.inter hU).preimage (by fun_prop),
    ⟨hpW, hmem e₀ s₀ hp⟩, (IsSmoothAlongFibres.comp_contDiff (g := fun y : F ↦ r (y - a))
      (r.contDiff.comp (contDiff_id.sub contDiff_const)) hσf (hO.preimage hf)).mono
      inter_subset_left, fun x hx ↦ ⟨?_, ?_⟩, fun q hq hqS ↦ ?_, fun v ↦ ?_,
    fun v hv ↦ hker ⟨v, hv⟩⟩
  · -- the dimension
    have hs : Function.Surjective (τ.toLinearMap.comp T.subtype) := fun w ↦ by
      obtain ⟨v, hv, rfl⟩ := hτT e₀ s₀ hp w
      exact ⟨⟨v, hv⟩, rfl⟩
    let e : T' ≃ₗ[ℝ] LinearMap.ker (τ.toLinearMap.comp T.subtype) :=
      { toFun := fun x ↦ ⟨j x, hτι _⟩
        map_add' := fun x y ↦ Subtype.ext (map_add j x y)
        map_smul' := fun b x ↦ Subtype.ext (map_smul j b x)
        invFun := fun y ↦ ⟨r (y.1 : F), by
          show ι (r (y.1 : F)) ∈ T
          rw [hker y.1 y.2]
          exact y.1.2⟩
        left_inv := fun x ↦ Subtype.ext (hr _)
        right_inv := fun y ↦ Subtype.ext (Subtype.ext (hker y.1 y.2)) }
    have h := (τ.toLinearMap.comp T.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top, ← e.finrank_eq,
      hS.finrank_span_tangentConeAt (p := (p, s₀)) hp] at h
    omega
  · show (a + ι (σ' x), x.2) ∈ S
    rw [hvalσ x hx]
    exact (hval _ hx.1).1
  · refine Subtype.ext ?_
    show r (π (ι (σ' x)) : F) = x.1
    rw [show ι (σ' x) = σ (f x) - a from eq_sub_of_add_eq' (hvalσ x hx), map_sub,
      (hval _ hx.1).2, show (f x).1 - π a = j x.1 from add_sub_cancel_left c _]
    exact hr _
  · obtain ⟨hqO, hqσ⟩ := huniq _ hq.1 hqS
    have hfq : f (π' q.1, q.2) = (π (a + ι q.1), q.2) := by
      refine Prod.ext ?_ rfl
      show c + j (π' q.1) = π (a + ι q.1)
      rw [hjπ]
      exact (map_add π a (ι q.1)).symm
    refine ⟨⟨show f (π' q.1, q.2) ∈ O by rwa [hfq], ?_⟩, ?_⟩
    · show (σ (f (π' q.1, q.2)), q.2) ∈ U
      rw [hfq, hqσ]
      exact hq.2
    · show r (σ (f (π' q.1, q.2)) - a) = q.1
      rw [hfq, hqσ, add_sub_cancel_left, hr]
  · have h : HasFDerivAt (fun y : T' ↦ σ' (y, s₀))
        (r.comp ((fibreDeriv σ (π p, s₀)).comp j)) (π' e₀) := by
      refine r.hasFDerivAt.comp (π' e₀) (HasFDerivAt.sub_const a ?_)
      exact HasFDerivAt.comp (g := fun y : T ↦ σ (y, s₀)) (π' e₀)
        (hσd (c + j (π' e₀)) hπc.symm)
        (j.hasFDerivAt.const_add c)
    show fderiv ℝ (fun y : T' ↦ σ' (y, s₀)) (π' e₀) v = v
    rw [h.fderiv]
    show r (fibreDeriv σ (π p, s₀) (j v)) = v
    rw [hDT]
    exact hr v

end CobordismSingularities.Excision
