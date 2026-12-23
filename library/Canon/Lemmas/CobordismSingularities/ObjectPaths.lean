import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Objects of bordisms with coloured boundary along paths

An object of the bordisms with coloured boundary of dimension `n` cut in `n` directions is a
family of coverings of the boxes, so it has no coloured boundary, and it is empty as soon as one of
its pullbacks along maps of vertex sets is.

## Main results

* `CobordismSingularities.not_mem_wall_of_object`: an object has no point on the hyperplane.
* `CobordismSingularities.eq_empty_of_preimage_object`: it is empty if a pullback is.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {r n m l l' : ℕ} {k : Fin (n + 1) → ℕ}

/-- In a family of manifolds of dimension equal to the number of directions, a tangent vector at a
point of a cut of the first direction vanishes when its box and simplex components do. -/
theorem eq_zero_of_cutProj_eq_zero (σ : PBordSimplex r (n + 1) (n + 1) k l)
    {x : Total r (n + 1) l} (hx : x ∈ σ.M) (j : Fin (k 0 + 1))
    (h1 : (σ.I 0).a j x.2.2 ≤ x.2.1 0) (h2 : x.2.1 0 ≤ (σ.I 0).b j x.2.2)
    {e : Ambient r (n + 1) l} (he : e ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient)
    (he0 : cutProj r (n + 1) l 0 e = 0) : e = 0 := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
  have hcut := σ.cut_submersive 0 j x hx h1 h2
  obtain ⟨-, hmap⟩ := (isSubmersiveOnAt_iff_map_tangentSpace hx').1 hcut
  obtain ⟨-, c, G, hc, hG, -, -⟩ := hcut
  let V := tangentSpace (Total.toAmbient '' σ.M) x.toAmbient
  have hV : Module.finrank ℝ V = n + 1 + l := by
    show Module.finrank ℝ (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient) = _
    rw [tangentSpace_eq_ker hG hx']
    have h := hG.finrank_ker_add
    rw [finrank_ambient] at h hc
    omega
  have hT : Module.finrank ℝ
      ((⊤ : Submodule ℝ ({i : Fin (n + 1) // 0 ≤ i} → ℝ)).prod (simplexDirection l)) =
        n + 1 + l := by
    let ψ := ((⊤ : Submodule ℝ ({i : Fin (n + 1) // 0 ≤ i} → ℝ)).subtype).prodMap
      (simplexDirection l).subtype
    have hrange : LinearMap.range ψ = (⊤ : Submodule ℝ _).prod (simplexDirection l) := by
      simp [ψ, LinearMap.range_prodMap, Submodule.range_subtype]
    have hinj : Function.Injective ψ :=
      Function.Injective.prodMap (Submodule.injective_subtype _) (Submodule.injective_subtype _)
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, finrank_top,
      finrank_simplexDirection_eq, Module.finrank_fintype_fun_eq_card]
    have : Fintype.card {i : Fin (n + 1) // 0 ≤ i} = n + 1 := by
      rw [Fintype.card_subtype]
      simp
    rw [this]
  let f := (cutProj r (n + 1) l 0).domRestrict V
  have hr : LinearMap.range f = V.map (cutProj r (n + 1) l 0) := LinearMap.range_domRestrict _ _
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, hmap, hT, hV] at h
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have hmem : (⟨e, he⟩ : V) ∈ LinearMap.ker f := he0
  rw [hker, Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

variable {k₀ : Fin (n + 1) → ℕ}

/-- An object of the bordisms with coloured boundary of dimension equal to the number of
directions has no point on the hyperplane. -/
theorem not_mem_wall_of_object {I : ∀ i : Fin (n + 1), IntSimplex (k₀ i) l} (hk : k₀ 0 = 0)
    (σ : StrSimplex F E r (n + 1) (n + 1) k₀ l) (hI : σ.I = I)
    (ht : GraphInf.IsTransverse I σ.graphInf) {y : Total r (n + 1) l} (hy : y ∈ σ.M) :
    extendZero r y.1 0 ≠ 0 := by
  intro h0
  have hj : Fin.last (k₀ 0) = 0 := Fin.ext (by simp [hk])
  have hb := σ.subset_box y hy 0
  rw [hj] at hb
  obtain ⟨z', ⟨q, rfl⟩, hpt, hne, hbox⟩ := ht.2 0 0
    ((y.toInf, (extendZero r 0, 0)), σ.total ⟨(y, 0), hy, Submodule.zero_mem _⟩)
    ⟨⟨(y, 0), hy, Submodule.zero_mem _⟩, rfl⟩ h0
    (by rw [← hI]; exact hb.1.le) (by rw [← hI]; exact hb.2.le)
  have hq : q.1.1 = y := Total.toInf_injective hpt
  refine hne ?_
  have hv : (q.1.2.1, q.1.2.2, (0 : Fin (l + 1) → ℝ)) ∈
      tangentSpace (Total.toAmbient '' σ.M) y.toAmbient := by
    rw [← hq]
    exact q.2.2
  have hz := eq_zero_of_cutProj_eq_zero σ.toPBordSimplex hy 0 hb.1.le hb.2.le hv
    (Prod.ext (funext fun i => hbox i.1 i.2) rfl)
  have hu : q.1.2.1 = 0 := congrArg Prod.fst hz
  show extendZero r q.1.2.1 0 = 0
  rw [hu]
  unfold extendZero
  split <;> rfl

/-- An object of the bordisms with coloured boundary is empty when one of its pullbacks along maps
of vertex sets is. -/
theorem eq_empty_of_preimage_object
    (p : StableBdryTuple F E (n + 1) (n + 1) m k₀ l) (hk : k₀ 0 = 0) (β : Fin m)
    (f : Fin (l' + 1) → Fin (l + 1)) (h : GraphInf.map f ⁻¹' p.1.2 β = ∅) : p.1.2 β = ∅ := by
  obtain ⟨q, hqI, htr, hG⟩ := p.2
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  obtain ⟨σ, hσI, hσG⟩ := hr β
  have hI : σ.I = p.1.1 := hσI.trans hqI
  have ht : GraphInf.IsTransverse p.1.1 σ.graphInf := by
    rw [hσG]
    exact htr β
  have hne : ∀ y ∈ σ.M, extendZero r y.1 0 ≠ 0 := fun y hy =>
    not_mem_wall_of_object hk σ hI ht hy
  have hcont : Continuous fun y : Total r (n + 1) l => extendZero r y.1 0 := by
    by_cases hr0 : 0 < r
    · simp only [extendZero, dif_pos hr0]
      fun_prop
    · simp only [extendZero, dif_neg hr0]
      fun_prop
  have hcont' : Continuous fun e : Ambient r (n + 1) l => extendZero r e.1 0 := by
    by_cases hr0 : 0 < r
    · simp only [extendZero, dif_pos hr0]
      fun_prop
    · simp only [extendZero, dif_neg hr0]
      fun_prop
  let W : Set (Ambient r (n + 1) l) := {e | 0 < extendZero r e.1 0}
  have hW : IsOpen W := isOpen_lt continuous_const hcont'
  have hWe : Total.toAmbient '' σ.M ∩ W =
      Total.toAmbient '' {y ∈ σ.M | 0 < extendZero r y.1 0} ∩ W := by
    ext e
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
      exact ⟨⟨y, ⟨hy, hyW⟩, rfl⟩, hyW⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
      exact ⟨⟨y, hy.1, rfl⟩, hyW⟩
  let τ : PBordSimplex r (n + 1) (n + 1) k₀ l :=
    { I := σ.I
      M := {y ∈ σ.M | 0 < extendZero r y.1 0}
      subset_box := fun x hx => σ.subset_box x hx.1
      isBounded := σ.isBounded.subset (Set.image_mono fun _ hx => hx.1)
      isClosed := fun x hx hbox => by
        have h1 : x ∈ σ.M := σ.isClosed x (closure_mono (fun _ h => h.1) hx) hbox
        have h2 : x ∈ {y | 0 ≤ extendZero r y.1 0} :=
          closure_minimal (fun y hy => hy.2.le) (isClosed_le continuous_const hcont) hx
        exact ⟨h1, lt_of_le_of_ne h2 (hne x h1).symm⟩
      proper := fun K hK hKc => by
        have he : {y ∈ σ.M | 0 < extendZero r y.1 0} ∩ Prod.snd ⁻¹' K =
            σ.M ∩ Prod.snd ⁻¹' K ∩ {y | 0 ≤ extendZero r y.1 0} := by
          ext y
          exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.le⟩,
            fun h => ⟨⟨h.1.1, lt_of_le_of_ne h.2 (hne y h.1.1).symm⟩, h.1.2⟩⟩
        rw [he]
        exact (σ.proper K hK hKc).inter_right (isClosed_le continuous_const hcont)
      submersion := fun x hx => (σ.submersion x hx.1).congr_inter hW hx.2 hWe
      cut_submersive := fun i j x hx h1 h2 =>
        (σ.cut_submersive i j x hx.1 h1 h2).congr_inter hW hx.2 hWe }
  have hτ : τ.M = ∅ := by
    have hj : Fin.last (k₀ 0) = 0 := Fin.ext (by simp [hk])
    refine τ.eq_empty_of_spatial_eq_empty 0 (fun x hx => ⟨0, ?_⟩)
      (fun x _ i hi => absurd hi (Fin.not_lt_zero i)) f ?_
    · have hb := τ.subset_box x hx 0
      rw [hj] at hb
      exact ⟨hb.1.le, hb.2.le⟩
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hz : (((extendZero r x.1, x.2), (extendZero r 0, (0 : Fin (n + 1) → ℝ))),
        σ.total ⟨(Total.map f x, 0), hx.1, Submodule.zero_mem _⟩) ∈
          GraphInf.map f ⁻¹' p.1.2 β := by
      rw [hG β, ← hσG]
      exact ⟨⟨⟨(Total.map f x, 0), hx.1, Submodule.zero_mem _⟩, rfl⟩, hx.2.le⟩
    rw [h] at hz
    exact hz
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  rw [hG β, ← hσG] at hz
  obtain ⟨⟨q', rfl⟩, hh⟩ := hz
  have : q'.1.1 ∈ τ.M := ⟨q'.2.1, lt_of_le_of_ne hh (hne _ q'.2.1).symm⟩
  rw [hτ] at this
  exact this

end CobordismSingularities
