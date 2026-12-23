import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.TangentProjection
import Canon.CobordismProgram.Submanifolds.Proofs.Family
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold

/-!
# Transferring fields between submanifolds

Let the points of a fibrewise submanifold be mapped to the points of a family, and let a linear
map at each point be, after orthogonal projection, an isomorphism of tangent spaces.  The values
of the family carried back by the inverse isomorphisms make the submanifold a family.  In
particular a family pulls back along transverse maps whose derivative need not be injective, as
soon as such isomorphisms are given.

## Main definitions

* `CobordismProgram.Emptying.transferMap`: the inverse isomorphism, defined on all of `E`.
* `CobordismProgram.Emptying.transfer`: the transferred member.

## Main results

* `CobordismProgram.Submanifolds.IsFamily.transfer`,
  `CobordismProgram.Submanifolds.IsFamily.transfer_preimage`.
-/

open Set Filter Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {T T' : Submodule ℝ E} {K : E →L[ℝ] E}

/-- The map inverting on `T'` the projection of `K` restricted to `T`. -/
def transferMap (T T' : Submodule ℝ E) (K : E →L[ℝ] E) : E →L[ℝ] E :=
  pseudoInverse T.starProjection (T'.starProjection ∘L K)

/-- The transfer map carries the one tangent space isomorphically onto the other. -/
theorem map_transferMap (hinj : InjOn (T'.starProjection ∘L K) T)
    (hd : Module.finrank ℝ T = Module.finrank ℝ T') :
    InjOn (transferMap T T' K) T' ∧ T'.map (transferMap T T' K).toLinearMap = T := by
  set G := T'.starProjection ∘L K with hG
  have hL : ∀ v ∈ T, transferMap T T' K (G v) = v := fun v hv ↦ pseudoInverse_apply hinj hv
  have hker : (G.toLinearMap ∘ₗ T.subtype).ker = ⊥ :=
    LinearMap.ker_eq_bot.2 fun a b h ↦ Subtype.ext (hinj a.2 b.2 h)
  have hmap : T.map G.toLinearMap = T' := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨v, -, rfl⟩
      exact T'.starProjection_apply_mem (K v)
    · rw [← hd, show T.map G.toLinearMap = (G.toLinearMap ∘ₗ T.subtype).range by
        rw [LinearMap.range_comp, Submodule.range_subtype],
        LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hker)]
  refine ⟨fun x hx y hy h ↦ ?_, le_antisymm ?_ fun v hv ↦ ?_⟩
  · rw [SetLike.mem_coe, ← hmap] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact congrArg G ((hL a ha).symm.trans (h.trans (hL b hb)))
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hmap] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    show transferMap T T' K (G a) ∈ T
    rw [hL a ha]
    exact ha
  · exact ⟨G v, T'.starProjection_apply_mem (K v), hL v hv⟩

/-- A map which is the identity on the tangent space transfers by the identity. -/
theorem transferMap_apply_of_eqOn (hK : ∀ v ∈ T, K v = v) {v : E} (hv : v ∈ T) :
    transferMap T T K v = v := by
  have hG : ∀ w ∈ T, (T.starProjection ∘L K) w = w := fun w hw ↦ by
    rw [ContinuousLinearMap.comp_apply, hK w hw, Submodule.starProjection_eq_self_iff.2 hw]
  have h := pseudoInverse_apply (G := T.starProjection ∘L K)
    (fun a ha b hb h ↦ by rwa [hG a ha, hG b hb] at h) hv
  rwa [hG v hv] at h

open Classical in
/-- The member on `C` whose value at `e` is that of `μ e` at `g e`, transferred by `K e`. -/
def transfer (C : Set E) (g : E → E) (K : E → E →L[ℝ] E) (μ : E → Member D) : Member D :=
  fun e ↦ if e ∈ C then
    (μ e (g e)).map (D.map (transferMap (tangentSpan C e) (tangentSpan (carrier (μ e)) (g e))
      (K e))) else none

variable {C : Set E} {g : E → E} {L : E → E →L[ℝ] E} {μ : E → Member D}

/-- The transferred value at a point. -/
theorem transfer_of_mem {e : E} (he : e ∈ C) : transfer C g L μ e =
    (μ e (g e)).map (D.map (transferMap (tangentSpan C e) (tangentSpan (carrier (μ e)) (g e))
      (L e))) := by
  simp only [transfer, if_pos he]

/-- The points of a transferred member. -/
theorem carrier_transfer (h : ∀ e ∈ C, g e ∈ carrier (μ e)) :
    carrier (transfer C g L μ) = C := by
  ext e
  by_cases he : e ∈ C
  · simpa [carrier, transfer_of_mem he, he] using h e he
  · simp [carrier, transfer, he]

/-- Where the point and the linear map change nothing the transferred member is the old one. -/
theorem transfer_eq {m : Member D} {e : E}
    (hm : ∀ h : e ∈ carrier m, D.IsAdmissible (tangentSpan (carrier m) e) ((m e).get h))
    (hμ : μ e (g e) = m e) (hC : C =ᶠ[𝓝 e] carrier m)
    (hT : e ∈ carrier m → tangentSpan (carrier (μ e)) (g e) = tangentSpan (carrier m) e)
    (hK : e ∈ carrier m → ∀ v ∈ tangentSpan (carrier m) e, L e v = v) :
    transfer C g L μ e = m e := by
  by_cases he : e ∈ C
  · have he' : e ∈ carrier m := hC.eq_of_nhds.mp he
    have hTC : tangentSpan C e = tangentSpan (carrier m) e :=
      congrArg (Submodule.span ℝ) (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 hC))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 he'
    have hy' : D.IsAdmissible (tangentSpan (carrier m) e) y := by simpa [hy] using hm he'
    rw [transfer_of_mem he, hμ, hTC, hT he', hy, Option.map_some,
      D.map_congr hy' (L' := ContinuousLinearMap.id ℝ E)
        fun v hv ↦ transferMap_apply_of_eqOn (hK he') hv, D.map_id]
  · rw [transfer, if_neg he, eq_none_of_notMem fun h ↦ he (hC.eq_of_nhds.mpr h)]

/-- Where nothing is moved the transferred member is the old one. -/
theorem transfer_eq_self {m : Member D} {e : E}
    (hm : ∀ h : e ∈ carrier m, D.IsAdmissible (tangentSpan (carrier m) e) ((m e).get h))
    (hμ : μ e = m) (hC : C =ᶠ[𝓝 e] carrier m) (hg : g e = e)
    (hK : e ∈ carrier m → ∀ v ∈ tangentSpan (carrier m) e, L e v = v) :
    transfer C g L μ e = m e :=
  transfer_eq hm (by rw [hμ, hg]) hC (fun _ ↦ by rw [hμ, hg]) hK

/-- The transferred member depends only on the germ of the carrier and the data at the point. -/
theorem transfer_congr {C' : Set E} {g' : E → E} {L' : E → E →L[ℝ] E} {μ' : E → Member D} {e : E}
    (hC : C =ᶠ[𝓝 e] C') (hg : g e = g' e) (hL : L e = L' e) (hμ : μ e = μ' e) :
    transfer C g L μ e = transfer C' g' L' μ' e := by
  have hTC : tangentSpan C e = tangentSpan C' e :=
    congrArg (Submodule.span ℝ) (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 hC))
  by_cases he : e ∈ C
  · rw [transfer_of_mem he, transfer_of_mem (hC.eq_of_nhds.mp he), hTC, hg, hL, hμ]
  · simp only [transfer, if_neg he, if_neg fun h : e ∈ C' ↦ he (hC.eq_of_nhds.mpr h)]

end CobordismProgram.Emptying

namespace CobordismProgram.Submanifolds.IsFamily

open Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P'] {d : ℕ}
  {v : P → Member D}

/-- A closed fibrewise submanifold with values transferred from a family is a family. -/
theorem transfer (hv : IsFamily D d univ v) {C : P' → Set E}
    (hC : IsFibrewiseSubmanifold d {q : E × P' | q.1 ∈ C q.2})
    (hcl : IsClosed {q : E × P' | q.1 ∈ C q.2}) {g : E × P' → E} {f : E × P' → P}
    {K : E × P' → E →L[ℝ] E} (hg : ContinuousOn g {q | q.1 ∈ C q.2})
    (hf : ContinuousOn f {q | q.1 ∈ C q.2}) (hK : ContinuousOn K {q | q.1 ∈ C q.2})
    (hmem : ∀ q, q.1 ∈ C q.2 → g q ∈ carrier (v (f q)))
    (hinj : ∀ q, q.1 ∈ C q.2 → InjOn
      ((tangentSpan (carrier (v (f q))) (g q)).starProjection ∘L K q) (tangentSpan (C q.2) q.1)) :
    IsFamily D d univ fun s ↦ Emptying.transfer (C s) (fun e ↦ g (e, s)) (fun e ↦ K (e, s))
      fun e ↦ v (f (e, s)) := by
  set S := {q : E × P' | q.1 ∈ C q.2}
  set v' : P' → Member D := fun s ↦ Emptying.transfer (C s) (fun e ↦ g (e, s))
    (fun e ↦ K (e, s)) fun e ↦ v (f (e, s))
  have hcar : ∀ s, carrier (v' s) = C s := fun s ↦
    carrier_transfer fun e he ↦ hmem (e, s) he
  have hS : familyGraph v' = S := by
    ext q
    show q.1 ∈ carrier (v' q.2) ↔ _
    rw [hcar]
    rfl
  let L : E × P' → E →L[ℝ] E := fun q ↦
    transferMap (tangentSpan (C q.2) q.1) (tangentSpan (carrier (v (f q))) (g q)) (K q)
  let p₀ : familyGraph v' → familyGraph v := fun p ↦
    ⟨(g p.1, f p.1), hmem p.1 (hS.le p.2)⟩
  have hval : ∀ p : familyGraph v', fieldValue v' p = D.map (L p.1) (fieldValue v (p₀ p)) := by
    intro p
    refine Option.some_injective _ ((some_fieldValue v' p).trans ?_)
    refine (transfer_of_mem (hS.le p.2)).trans ?_
    show (v (p₀ p).1.2 (p₀ p).1.1).map _ = _
    rw [← some_fieldValue v (p₀ p)]
    rfl
  clear_value v'
  refine ⟨fun _ ↦ subset_univ _, hS ▸ hC, fun p hp _ ↦ ?_, ?_, fun p ↦ ?_⟩
  · rw [hS] at hp ⊢
    rwa [hcl.closure_eq] at hp
  · refine Continuous.congr ?_ fun p ↦ (hval p).symm
    have hι : Continuous fun p : familyGraph v' ↦ (⟨p.1, hS.le p.2⟩ : S) :=
      continuous_subtype_val.subtype_mk _
    have hp₀ : Continuous p₀ :=
      ((hg.comp_continuous continuous_subtype_val fun p ↦ hS.le p.2).prodMk
        (hf.comp_continuous continuous_subtype_val fun p ↦ hS.le p.2)).subtype_mk _
    have hQ₀ : Continuous fun p : S ↦ (tangentSpan (C p.1.2) p.1.1).starProjection :=
      continuous_tangentProjection hC
    have hQ₁ : Continuous fun p : familyGraph v ↦
        (tangentSpan (carrier (v p.1.2)) p.1.1).starProjection :=
      continuous_tangentProjection hv.isSubmanifold
    have hQ : Continuous fun p : familyGraph v' ↦
        (tangentSpan (C p.1.2) p.1.1).starProjection := by
      have h := hQ₀.comp hι
      simpa only [Function.comp_def] using h
    have hQ' : Continuous fun p : familyGraph v' ↦
        (tangentSpan (carrier (v (f p.1))) (g p.1)).starProjection := by
      have h := hQ₁.comp hp₀
      simpa only [Function.comp_def, p₀] using h
    have hG : Continuous fun p : familyGraph v' ↦
        (tangentSpan (carrier (v (f p.1))) (g p.1)).starProjection ∘L K p.1 :=
      hQ'.clm_comp (hK.comp_continuous continuous_subtype_val fun p ↦ hS.le p.2)
    have hL : Continuous fun p : familyGraph v' ↦ L p.1 :=
      continuous_iff_continuousAt.2 fun p ↦ continuousAt_pseudoInverse hQ.continuousAt
        hG.continuousAt (isUnit_gram (hinj p.1 (hS.le p.2)))
    exact D.continuous_map.comp (hL.prodMk (hv.continuous_value.comp hp₀))
  · have hpS : p.1.1 ∈ C p.1.2 := hS.le p.2
    obtain ⟨h₁, h₂⟩ := map_transferMap (hinj p.1 hpS)
      ((hC.finrank_span_tangentConeAt (p := p.1) hpS).trans
        (hv.isSubmanifold.finrank_span_tangentConeAt (p₀ p).2).symm)
    have h := D.isAdmissible_map (hv.isAdmissible (p₀ p)) h₁
    rw [hval]
    have hT : tangentSpan (carrier (v' p.1.2)) p.1.1 = tangentSpan (C p.1.2) p.1.1 := by
      rw [hcar]
    rw [hT, ← h₂]
    exact h

/-- A family pulls back along transverse maps, transferring values by linear maps whose
projections are injective on the new tangent spaces. -/
theorem transfer_preimage (hv : IsFamily D d univ v) {g : E × P' → E} {f : P' → P}
    {K : E × P' → E →L[ℝ] E} (hg : IsSmoothAlongFibres g univ) (hf : Continuous f)
    (hK : ContinuousOn K {q | g q ∈ carrier (v (f q.2))})
    (htrans : ∀ q, g q ∈ carrier (v (f q.2)) →
      (fibreDeriv g q).range ⊔ tangentSpan (carrier (v (f q.2))) (g q) = ⊤)
    (hker : ∀ q, g q ∈ carrier (v (f q.2)) → ∀ w,
      fibreDeriv g q w ∈ tangentSpan (carrier (v (f q.2))) (g q) →
        K q w ∈ (tangentSpan (carrier (v (f q.2))) (g q))ᗮ → w = 0) :
    IsFamily D d univ fun s ↦ Emptying.transfer ((fun e ↦ g (e, s)) ⁻¹' carrier (v (f s)))
      (fun e ↦ g (e, s)) (fun e ↦ K (e, s)) fun _ ↦ v (f s) := by
  have hgc : Continuous g := continuousOn_univ.1 hg.continuousOn
  obtain ⟨hS', hT⟩ := hv.isSubmanifold.preimage_transverse (Ψ := g) (d' := d) hf isOpen_univ hg
    rfl fun q _ h ↦ htrans q h
  simp only [univ_inter] at hS' hT
  have hcl : IsClosed (familyGraph v) :=
    isClosed_of_closure_subset fun p hp ↦ hv.isClosed p hp trivial
  refine hv.transfer (C := fun s ↦ (fun e ↦ g (e, s)) ⁻¹' carrier (v (f s)))
    (f := fun q ↦ f q.2) hS' (hcl.preimage (hgc.prodMk (hf.comp continuous_snd)))
    hgc.continuousOn (hf.comp continuous_snd).continuousOn hK (fun q hq ↦ hq) fun q hq ↦ ?_
  set G := (tangentSpan (carrier (v (f q.2))) (g q)).starProjection ∘L K q
  have key : ∀ w ∈ tangentSpan ((fun e ↦ g (e, q.2)) ⁻¹' carrier (v (f q.2))) q.1,
      G w = 0 → w = 0 := fun w hw h0 ↦ by
    refine hker q hq w ?_ ((Submodule.starProjection_apply_eq_zero_iff _).1 h0)
    have h : w ∈ _ := (hT q hq).le hw
    exact h
  intro a ha b hb hab
  exact sub_eq_zero.1 (key _ (Submodule.sub_mem _ ha hb) (by rw [map_sub, hab, sub_self]))

end CobordismProgram.Submanifolds.IsFamily
