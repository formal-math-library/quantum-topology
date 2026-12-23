import Canon.Bordism.Higher.PBord
import Canon.Lemmas.Bordism.Higher.Looped.LinearFamily

/-!
# Images of simplices of bordisms under families of injective linear maps

A smooth family, over the extended simplex, of injective linear maps `ℝ^r × ℝ^d → ℝ^r' × ℝ^d'`
carries a simplex of bordisms to one with new intervals, provided that it carries the family of
boxes into the new one, properly and boundedly, and that wherever a point lies over a new
interval in a direction `i'` it lay over an old interval in a direction `i` such that the
coordinates `≥ i'` are among the coordinates `≥ i` and are kept by the family.

## Main results

* `HigherBord.Total.applyFamily L`: the map of total spaces of a family.
* `HigherBord.PBordSimplex.exists_image_family`: the image of a simplex.
-/

open scoped ContDiff

namespace HigherBord

variable {r r' n d d' l : ℕ} {k : Fin d → ℕ} {k' : Fin d' → ℕ}

/-- The map of total spaces given by a family of linear maps. -/
def Total.applyFamily
    (L : (Fin (l + 1) → ℝ) → ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin r' → ℝ) × (Fin d' → ℝ))
    (x : Total r d l) : Total r' d' l :=
  ((L x.2.2.1 (x.1, x.2.1)).1, (L x.2.2.1 (x.1, x.2.1)).2, x.2.2)

/-- The ambient space with the simplex coordinates split off. -/
def Ambient.assoc (r d l : ℕ) :
    Ambient r d l ≃L[ℝ] ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Fin r → ℝ) (Fin d → ℝ) (Fin (l + 1) → ℝ)).symm

/-- Submersivity is carried by linear equivalences. -/
private theorem IsSubmersiveOnAt.preimage_equiv {E E' G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [AddCommGroup G] [Module ℝ G]
    {m : ℕ} {M : Set E}
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} (e : E' ≃L[ℝ] E) {p' : E' →ₗ[ℝ] G} {x' : E'}
    (hp : ∀ v, p' v = p (e v)) (h : IsSubmersiveOnAt m M p T (e x')) :
    IsSubmersiveOnAt m (e ⁻¹' M) p' T x' := by
  refine h.preimage_linear (e : E' →L[ℝ] E) ?_ (fun K _ y => ?_) (fun K hK w hw => ?_)
    fun v hv => by rw [hp]; exact hv
  · rw [e.toLinearEquiv.finrank_eq]
  · exact ⟨e.symm y, 0, K.zero_mem, by simp⟩
  · obtain ⟨v, hv, hpv⟩ := hK w hw
    exact ⟨e.symm v, by simpa using hv, by rw [hp, e.apply_symm_apply, hpv]⟩

variable {L : (Fin (l + 1) → ℝ) → ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin r' → ℝ) × (Fin d' → ℝ)}

/-- The map of a family is continuous. -/
theorem Total.continuous_applyFamily (hL : ContDiff ℝ ∞ L) :
    Continuous (Total.applyFamily (r := r) (d := d) L) := by
  have h : Continuous fun x : Total r d l => L x.2.2.1 (x.1, x.2.1) :=
    ((hL.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
      ).clm_apply (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact h.fst.prodMk (h.snd.prodMk (continuous_snd.comp continuous_snd))

/-- A linear map that the family keeps is kept by its derivative. -/
theorem apply_fderiv_family {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hL : ContDiff ℝ ∞ L)
    (P : ((Fin r' → ℝ) × (Fin d' → ℝ)) × (Fin (l + 1) → ℝ) →L[ℝ] G)
    (P₀ : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) →L[ℝ] G)
    (h : ∀ y, P (L y.2 y.1, y.2) = P₀ y) (x e : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ)) :
    P (fderiv ℝ (fun y : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) => (L y.2 y.1, y.2))
      x e) = P₀ e := by
  have hΛ : ContDiff ℝ ∞
      fun y : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) => (L y.2 y.1, y.2) :=
    ((hL.comp contDiff_snd).clm_apply contDiff_fst).prodMk contDiff_snd
  have h1 := fderiv_comp (𝕜 := ℝ) x P.differentiableAt (hΛ.differentiable (by simp) x)
  rw [P.fderiv, show (P ∘ fun y : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) =>
    (L y.2 y.1, y.2)) = P₀ from funext h, P₀.fderiv] at h1
  exact (congrArg (fun t => t e) h1).symm

/-- The image of the ambient set of a set under the map of a family. -/
theorem Ambient.assoc_preimage_image (M : Set (Total r d l)) :
    Total.toAmbient '' (Total.applyFamily L '' M) = Ambient.assoc r' d' l ⁻¹'
      ((fun y : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) => (L y.2 y.1, y.2)) ''
        (Ambient.assoc r d l '' (Total.toAmbient '' M))) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    refine ⟨_, ⟨x, hx, rfl⟩, (Ambient.assoc r' d' l).injective ?_⟩
    exact hy

/-- Submersivity on the image of a set under the map of a family. -/
theorem IsSubmersiveOnAt.applyFamily (hL : ContDiff ℝ ∞ L) (hinj : ∀ s, Function.Injective (L s))
    {m : ℕ} {M : Set (Total r d l)} {x : Total r d l}
    {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G']
    {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G} {p' : Ambient r' d' l →ₗ[ℝ] G'}
    {T' : Submodule ℝ G'}
    (h : IsSubmersiveOnAt m (Total.toAmbient '' M) p T x.toAmbient)
    (hT : ∀ w' ∈ T', ∃ w ∈ T, ∀ e : Ambient r d l, p e = w →
      p' ((Ambient.assoc r' d' l).symm (fderiv ℝ
        (fun y : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) => (L y.2 y.1, y.2))
          (Ambient.assoc r d l x.toAmbient) (Ambient.assoc r d l e))) = w')
    (hmaps : ∀ e : Ambient r d l, p e ∈ T →
      p' ((Ambient.assoc r' d' l).symm (fderiv ℝ
        (fun y : ((Fin r → ℝ) × (Fin d → ℝ)) × (Fin (l + 1) → ℝ) => (L y.2 y.1, y.2))
          (Ambient.assoc r d l x.toAmbient) (Ambient.assoc r d l e))) ∈ T') :
    IsSubmersiveOnAt m (Total.toAmbient '' (Total.applyFamily L '' M)) p' T'
      (Total.applyFamily L x).toAmbient := by
  rw [Ambient.assoc_preimage_image]
  refine IsSubmersiveOnAt.preimage_equiv (Ambient.assoc r' d' l)
    (p := p'.comp (Ambient.assoc r' d' l).symm.toLinearEquiv.toLinearMap)
    (fun v => (congrArg p' ((Ambient.assoc r' d' l).symm_apply_apply v)).symm) ?_
  have h' : IsSubmersiveOnAt m (Ambient.assoc r d l '' (Total.toAmbient '' M))
      (p.comp (Ambient.assoc r d l).symm.toLinearEquiv.toLinearMap) T
      (Ambient.assoc r d l x.toAmbient) := by
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    exact IsSubmersiveOnAt.preimage_equiv (Ambient.assoc r d l).symm (fun _ => rfl)
      (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  refine h'.image_family L hL hinj (fun w' hw' => ?_) fun e he => by
    have := hmaps ((Ambient.assoc r d l).symm e) he
    rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  obtain ⟨w, hw, hwe⟩ := hT w' hw'
  refine ⟨w, hw, fun e he => ?_⟩
  have := hwe ((Ambient.assoc r d l).symm e) he
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  exact this

/-- The image of a simplex of bordisms under a family of injective linear maps, with new
intervals `I'`. -/
theorem PBordSimplex.exists_image_family (σ : PBordSimplex r n d k l)
    (I' : ∀ i : Fin d', IntSimplex (k' i) l) (hL : ContDiff ℝ ∞ L)
    (hinj : ∀ s, Function.Injective (L s))
    (hbox : ∀ x ∈ σ.M, (Total.applyFamily L x).2 ∈ boxFamily I')
    (hbdd : Bornology.IsBounded (Prod.fst '' (Total.applyFamily L '' σ.M)))
    (hproper : ∀ K, K ⊆ boxFamily I' → IsCompact K → ∃ K₀, K₀ ⊆ boxFamily σ.I ∧ IsCompact K₀ ∧
      ∀ x ∈ σ.M, (Total.applyFamily L x).2 ∈ K → x.2 ∈ K₀)
    (hcut : ∀ i' j', ∀ x ∈ σ.M, (I' i').a j' x.2.2 ≤ (Total.applyFamily L x).2.1 i' →
      (Total.applyFamily L x).2.1 i' ≤ (I' i').b j' x.2.2 →
      ∃ (i : Fin d) (ι : {a : Fin d' // i' ≤ a} → {a : Fin d // i ≤ a}),
        Function.Injective ι ∧ (∀ s z a, (L s z).2 a.1 = z.2 (ι a).1) ∧
        ∃ j, (σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) :
    ∃ τ : PBordSimplex r' n d' k' l, τ.I = I' ∧ τ.M = Total.applyFamily L '' σ.M := by
  have hcompact : ∀ K, K ⊆ boxFamily I' → IsCompact K →
      IsCompact (Total.applyFamily L '' σ.M ∩ Prod.snd ⁻¹' K) := by
    intro K hK hKc
    obtain ⟨K₀, hK₀, hK₀c, hx⟩ := hproper K hK hKc
    refine ((σ.proper K₀ hK₀ hK₀c).image (Total.continuous_applyFamily hL)).of_isClosed_subset
      ?_ ?_
    · have h1 : Total.applyFamily L '' σ.M ∩ Prod.snd ⁻¹' K =
          Total.applyFamily L '' (σ.M ∩ Prod.snd ⁻¹' K₀) ∩ Prod.snd ⁻¹' K := by
        ext y
        constructor
        · rintro ⟨⟨x, hxM, rfl⟩, hy⟩
          exact ⟨⟨x, ⟨hxM, hx x hxM hy⟩, rfl⟩, hy⟩
        · rintro ⟨⟨x, hxM, rfl⟩, hy⟩
          exact ⟨⟨x, hxM.1, rfl⟩, hy⟩
      rw [h1]
      exact ((σ.proper K₀ hK₀ hK₀c).image (Total.continuous_applyFamily hL)).isClosed.inter
        (hKc.isClosed.preimage continuous_snd)
    · rintro _ ⟨⟨x, hxM, rfl⟩, hy⟩
      exact ⟨x, ⟨hxM, hx x hxM hy⟩, rfl⟩
  refine ⟨{ I := I', M := Total.applyFamily L '' σ.M, subset_box := ?_, isBounded := hbdd
            isClosed := ?_, proper := hcompact, submersion := ?_, cut_submersive := ?_ }, rfl, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hbox x hx
  · intro x hx hb
    have hc : LocallyCompactSpace (ExtSimplex l) :=
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const).locallyCompactSpace
    refine mem_of_mem_closure_of_isCompact_inter_preimage ?_ hcompact hx hb
    rw [show boxFamily I' = ⋂ i : Fin d', {q : (Fin d' → ℝ) × ExtSimplex l |
      (I' i).a 0 q.2 < q.1 i ∧ q.1 i < (I' i).b (Fin.last (k' i)) q.2} from
      Set.ext fun q => by simp [boxFamily]]
    refine isOpen_iInter_of_finite fun i => ?_
    obtain ⟨A, hA, hA'⟩ := (I' i).smooth_a 0
    obtain ⟨B, hB, hB'⟩ := (I' i).smooth_b (Fin.last (k' i))
    have hq : Continuous fun q : (Fin d' → ℝ) × ExtSimplex l => q.1 i :=
      (continuous_apply i).comp continuous_fst
    exact (isOpen_lt ((((hA.continuous.comp continuous_subtype_val).congr hA')).comp
      continuous_snd) hq).inter (isOpen_lt hq
        (((hB.continuous.comp continuous_subtype_val).congr hB').comp continuous_snd))
  · rintro _ ⟨x, hx, rfl⟩
    refine (σ.submersion x hx).applyFamily hL hinj (fun w hw => ⟨w, hw, fun e he => ?_⟩) fun e he =>
      (apply_fderiv_family hL (ContinuousLinearMap.snd ℝ _ _)
        (ContinuousLinearMap.snd ℝ _ _) (fun _ => rfl) _ _).symm ▸ he
    exact (apply_fderiv_family hL (ContinuousLinearMap.snd ℝ _ _)
      (ContinuousLinearMap.snd ℝ _ _) (fun _ => rfl) _ _).trans he
  · rintro i' j' _ ⟨x, hx, rfl⟩ h1 h2
    obtain ⟨i, ι, hι, hkeep, j, hj1, hj2⟩ := hcut i' j' x hx h1 h2
    refine (σ.cut_submersive i j x hx hj1 hj2).applyFamily hL hinj (fun w' hw' => ?_) fun e he => by
      refine ⟨trivial, ?_⟩
      have h3 := apply_fderiv_family hL (ContinuousLinearMap.snd ℝ _ _)
        (ContinuousLinearMap.snd ℝ _ _) (fun _ => rfl) (Ambient.assoc r d l x.toAmbient)
        (Ambient.assoc r d l e)
      exact Set.mem_of_eq_of_mem h3 he.2
    obtain ⟨u, h'⟩ := w'
    refine ⟨(Function.extend ι u 0, h'), ⟨Submodule.mem_top, hw'.2⟩, fun e he => ?_⟩
    refine Prod.ext (funext fun a => ?_) ?_
    · refine (apply_fderiv_family hL
        (((ContinuousLinearMap.proj a.1).comp (ContinuousLinearMap.snd ℝ _ _)).comp
          (ContinuousLinearMap.fst ℝ _ _))
        (((ContinuousLinearMap.proj (ι a).1).comp (ContinuousLinearMap.snd ℝ _ _)).comp
          (ContinuousLinearMap.fst ℝ _ _)) (fun y => hkeep y.2 y.1 a) _ _).trans ?_
      exact (congrFun (congrArg Prod.fst he) (ι a)).trans (hι.extend_apply u 0 a)
    · exact (apply_fderiv_family hL (ContinuousLinearMap.snd ℝ _ _)
        (ContinuousLinearMap.snd ℝ _ _) (fun _ => rfl) _ _).trans (congrArg Prod.snd he)

end HigherBord
