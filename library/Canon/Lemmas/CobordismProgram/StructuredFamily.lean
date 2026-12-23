import Canon.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Restriction, pullback, stabilisation and gluing of structured families

The four operations on smooth families of manifolds with a tangential structure that make the
cobordism category a simplicial category: cutting down to an open set of the base, pulling back
along a smooth or affine map of extended simplices, adding coordinates to the euclidean space, and
gluing families that agree over the intersection of two open sets of the base.
-/

namespace CobordismProgram

open Bundle HigherBord

open scoped ContDiff

variable {r k l m d : ℕ} {M M' : Set (Total r k l)} {Ω Ω' : Set ((Fin k → ℝ) × ExtSimplex l)}

/-- An open set of the base is cut out of the total space by an open set of the ambient space. -/
theorem exists_isOpen_ambient_of_isOpen (r : ℕ) (hΩ : IsOpen Ω) :
    ∃ W : Set (Ambient r k l), IsOpen W ∧ ∀ x : Total r k l, x.toAmbient ∈ W ↔ x.2 ∈ Ω := by
  obtain ⟨W, hW, hWΩ⟩ :=
    Total.isInducing_toAmbient.isOpen_iff.1 (hΩ.preimage (continuous_snd :
      Continuous (Prod.snd : Total r k l → (Fin k → ℝ) × ExtSimplex l)))
  exact ⟨W, hW, fun x => Set.ext_iff.1 hWΩ x⟩

/-- The image of the part of a set over an open set of the base is cut out of the image. -/
theorem image_inter_domain {W : Set (Ambient r k l)}
    (hW : ∀ x : Total r k l, x.toAmbient ∈ W ↔ x.2 ∈ Ω) (M : Set (Total r k l)) :
    Total.toAmbient '' (M ∩ Prod.snd ⁻¹' Ω) = Total.toAmbient '' M ∩ W := by
  ext e
  constructor
  · rintro ⟨x, ⟨hxM, hxΩ⟩, rfl⟩
    exact ⟨⟨x, hxM, rfl⟩, (hW x).2 hxΩ⟩
  · rintro ⟨⟨x, hxM, rfl⟩, hxW⟩
    exact ⟨x, ⟨hxM, (hW x).1 hxW⟩, rfl⟩

/-- Cutting down to an open set of the base keeps the vertical tangent spaces over it. -/
theorem verticalSpace_inter_domain (M : Set (Total r k l)) (hΩ : IsOpen Ω) {x : Total r k l}
    (hx : x.2 ∈ Ω) : verticalSpace (M ∩ Prod.snd ⁻¹' Ω) x = verticalSpace M x := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_of_isOpen r hΩ
  unfold verticalSpace
  rw [image_inter_domain hW, tangentSpace_inter_of_isOpen hWo ((hW x).2 hx)]

namespace IsFamily

/-- A family is cut down to its part over an open set. -/
theorem inter (h : IsFamily d Ω M) {O : Set ((Fin k → ℝ) × ExtSimplex l)} (hO : IsOpen O) :
    IsFamily d (Ω ∩ O) (M ∩ Prod.snd ⁻¹' O) where
  mem_domain _ hx := ⟨h.mem_domain _ hx.1, hx.2⟩
  isCompact_inter K hK hKc := by
    have : M ∩ Prod.snd ⁻¹' O ∩ Prod.snd ⁻¹' K = M ∩ Prod.snd ⁻¹' K := by
      ext x
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, (hK hx.2).2⟩, hx.2⟩⟩
    rw [this]
    exact h.isCompact_inter K (hK.trans Set.inter_subset_left) hKc
  submersion x hx := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_of_isOpen r hO
    rw [image_inter_domain hW]
    exact (h.submersion x hx.1).inter_open hWo ((hW x).2 hx.2)

/-- A family is cut down to an open subset of the base. -/
theorem restrict (h : IsFamily d Ω M) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsFamily d Ω' (M ∩ Prod.snd ⁻¹' Ω') := by
  simpa [Set.inter_eq_right.2 hsub] using h.inter hΩ'

variable {P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ}

/-- A family is pulled back along the map of extended simplices of a smooth map of the simplex
coordinates that preserves their sum. -/
theorem reparam (h : IsFamily d Ω M) (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) :
    IsFamily d {q | (q.1, ExtSimplex.reparam P hP q.2) ∈ Ω} (Total.reparam P hP ⁻¹' M) where
  mem_domain x hx := h.mem_domain _ hx
  isCompact_inter K hK hKc := by
    let φ : (Fin k → ℝ) × ExtSimplex m → (Fin k → ℝ) × ExtSimplex l :=
      fun q => (q.1, ExtSimplex.reparam P hP q.2)
    have hφ : Continuous φ := continuous_fst.prodMk (Continuous.subtype_mk
      (hPs.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
    have hC : IsCompact (M ∩ Prod.snd ⁻¹' (φ '' K)) :=
      h.isCompact_inter _ (Set.image_subset_iff.2 hK) (hKc.image hφ)
    have hsub : Total.reparam P hP ⁻¹' M ∩ Prod.snd ⁻¹' K ⊆
        (Prod.fst '' (M ∩ Prod.snd ⁻¹' (φ '' K))) ×ˢ K := by
      rintro x ⟨hxM, hxK⟩
      exact ⟨⟨Total.reparam P hP x, ⟨hxM, ⟨x.2, hxK, rfl⟩⟩, rfl⟩, hxK⟩
    have h1 : Total.reparam P hP ⁻¹' M ∩ Prod.snd ⁻¹' K =
        Total.reparam P hP ⁻¹' (M ∩ Prod.snd ⁻¹' (φ '' K)) ∩ Prod.snd ⁻¹' K := by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, ⟨x.2, hx.2, rfl⟩⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
    refine ((hC.image continuous_fst).prod hKc).of_isClosed_subset ?_ hsub
    rw [h1]
    exact (hC.isClosed.preimage (Total.continuous_reparam hPs.continuous hP)).inter
      (hKc.isClosed.preimage continuous_snd)
  submersion x hx := by
    rw [← Ambient.reparam_preimage_image]
    have hs := h.submersion _ hx
    rw [Total.toAmbient_reparam] at hs
    refine hs.preimage_contDiff (Ambient.contDiff_reparam hPs) ?_ ?_ ?_ fun e he => by
      rw [Ambient.fderiv_reparam hPs] at he
      simpa [simplexProj, mem_simplexDirection, sum_fderiv_of_sum_eq hPs hP] using he
    · rw [finrank_ambient, finrank_ambient]; omega
    · intro K hK y
      set c : ℝ := ∑ i, y.2.2 i with hc
      obtain ⟨e, heK, he⟩ := hK (y.2.2 - fderiv ℝ P x.toAmbient.2.2 (Pi.single 0 c)) (by
        rw [mem_simplexDirection]
        simp [Finset.sum_sub_distrib, sum_fderiv_of_sum_eq hPs hP, hc])
      refine ⟨(y.1 - e.1, y.2.1 - e.2.1, Pi.single 0 c), e, heK, ?_⟩
      rw [Ambient.fderiv_reparam hPs]
      change simplexProj r k l e = _ at he
      simp only [simplexProj, LinearMap.coe_mk, AddHom.coe_mk] at he
      exact Prod.ext (by simp) (Prod.ext (by simp) (by simp [he]))
    · intro K hK w hw
      obtain ⟨e, heK, he⟩ := hK (fderiv ℝ P x.toAmbient.2.2 w) (by
        rw [mem_simplexDirection] at hw ⊢
        rw [sum_fderiv_of_sum_eq hPs hP, hw])
      refine ⟨(e.1, e.2.1, w), ?_, rfl⟩
      rw [Ambient.fderiv_reparam hPs]
      convert heK using 1
      exact Prod.ext rfl (Prod.ext rfl he.symm)

/-- Pulling back along a smooth map of extended simplices keeps the vertical tangent spaces. -/
theorem verticalSpace_reparam (h : IsFamily d Ω M) (hPs : ContDiff ℝ ∞ P)
    (hP : ∀ x, ∑ j, P x j = ∑ i, x i) {x : Total r k m} (hx : Total.reparam P hP x ∈ M) :
    verticalSpace (Total.reparam P hP ⁻¹' M) x = verticalSpace M (Total.reparam P hP x) := by
  obtain ⟨-, c, F, -, hF, -, hT⟩ := h.submersion _ hx
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hF
  let Φ : Ambient r k m → Ambient r k l := Ambient.reparam r k P
  have hΦ : ContDiff ℝ ∞ Φ := Ambient.contDiff_reparam hPs
  have hd : fderiv ℝ (F ∘ Φ) x.toAmbient =
      (fderiv ℝ F (Φ x.toAmbient)).comp (fderiv ℝ Φ x.toAmbient) :=
    fderiv_comp _ (hFs.differentiable (by simp) _) (hΦ.differentiable (by simp) _)
  have hF' : IsLocalEquation (Total.toAmbient '' (Total.reparam P hP ⁻¹' M)) x.toAmbient
      (F ∘ Φ) := by
    refine ⟨hFs.comp hΦ, fun y => ?_, Φ ⁻¹' U, hU.preimage hΦ.continuous, hxU, ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj y
      obtain ⟨e₀, he₀, hpe⟩ := hT (e.2.2 - fderiv ℝ P x.toAmbient.2.2
        (Pi.single 0 (∑ i, e.2.2 i))) (by
          rw [mem_simplexDirection]
          simp [Finset.sum_sub_distrib, sum_fderiv_of_sum_eq hPs hP])
      refine ⟨(e.1 - e₀.1, e.2.1 - e₀.2.1, Pi.single 0 (∑ i, e.2.2 i)), ?_⟩
      rw [hd, ContinuousLinearMap.comp_apply, Ambient.fderiv_reparam hPs]
      have h2 : e₀.2.2 = e.2.2 - fderiv ℝ P x.toAmbient.2.2 (Pi.single 0 (∑ i, e.2.2 i)) := hpe
      have h3 : ((e.1 - e₀.1, e.2.1 - e₀.2.1,
          fderiv ℝ P x.toAmbient.2.2 (Pi.single 0 (∑ i, e.2.2 i))) : Ambient r k l) = e - e₀ :=
        Prod.ext rfl (Prod.ext rfl (by simp [h2]))
      rw [h3, map_sub, Total.toAmbient_reparam] at *
      rw [show fderiv ℝ F (Φ x.toAmbient) e₀ = 0 from he₀, sub_zero]
    · rw [← Ambient.reparam_preimage_image, ← Set.preimage_inter, hMU, Set.preimage_inter]
      rfl
  ext v
  unfold verticalSpace
  simp only [Submodule.mem_comap]
  rw [tangentSpace_eq_ker hF' ⟨x, hx, rfl⟩, tangentSpace_eq_ker hF ⟨_, hx, rfl⟩,
    LinearMap.mem_ker, LinearMap.mem_ker]
  change fderiv ℝ (F ∘ Φ) x.toAmbient (v.1, v.2, 0) = 0 ↔
    fderiv ℝ F (Φ x.toAmbient) (v.1, v.2, 0) = 0
  rw [hd, ContinuousLinearMap.comp_apply, Ambient.fderiv_reparam hPs, map_zero]

/-- A family is pulled back along a map of extended simplices. -/
theorem pullback (h : IsFamily d Ω M) (f : Fin (m + 1) → Fin (l + 1)) :
    IsFamily d {q | (q.1, ExtSimplex.map f q.2) ∈ Ω} (Total.map f ⁻¹' M) :=
  h.reparam (ExtSimplex.pushforward f).contDiff (ExtSimplex.sum_pushforward f)

/-- The part of `ℝ^(r+1) × ℝ^k × |Δ^l|_e` over a family, with vanishing last coordinate, is a
family. -/
theorem stabilize (h : IsFamily d Ω M) :
    IsFamily d Ω {x : Total (r + 1) k l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0} where
  mem_domain x hx := h.mem_domain _ hx.1
  isCompact_inter K hK hKc := by
    let ι : Total r k l → Total (r + 1) k l := fun y => (Fin.snoc y.1 0, y.2)
    have hι : Continuous ι :=
      (Continuous.finSnoc (A := fun _ => ℝ) continuous_fst continuous_const).prodMk continuous_snd
    have he : {x : Total (r + 1) k l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0} ∩ Prod.snd ⁻¹' K =
        ι '' (M ∩ Prod.snd ⁻¹' K) := by
      ext x
      constructor
      · rintro ⟨⟨hx, hx0⟩, hxK⟩
        refine ⟨x.dropLast, ⟨hx, hxK⟩, Prod.ext (funext fun i => ?_) rfl⟩
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [ι, hx0]
        · simp [ι, Total.dropLast]
      · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
        have : Total.dropLast (ι y) = y :=
          Prod.ext (funext fun i => by simp [ι, Total.dropLast]) rfl
        exact ⟨⟨this.symm ▸ hy, by simp [ι]⟩, hyK⟩
    rw [he]
    exact (h.isCompact_inter K hK hKc).image hι
  submersion _ hx := (h.submersion _ hx.1).dropLast hx.2

/-- The vertical vectors of a family with one coordinate added. -/
theorem mem_verticalSpace_stabilize (h : IsFamily d Ω M) {x : Total (r + 1) k l}
    (hx : x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0) (v : (Fin (r + 1) → ℝ) × (Fin k → ℝ)) :
    v ∈ verticalSpace {x : Total (r + 1) k l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0} x ↔
      ((fun i => v.1 i.castSucc, v.2) : (Fin r → ℝ) × (Fin k → ℝ)) ∈
        verticalSpace M x.dropLast ∧ v.1 (Fin.last r) = 0 := by
  obtain ⟨-, c, F, -, hF, -⟩ := h.submersion _ hx.1
  have hxM : Ambient.dropLast r k l x.toAmbient ∈ Total.toAmbient '' M :=
    ⟨x.dropLast, hx.1, rfl⟩
  have hx0 : Ambient.lastCoord r k l x.toAmbient = 0 := hx.2
  have hT := tangentSpace_preimage_inter_ker (Ambient.dropLast r k l) (Ambient.lastCoord r k l)
    (fun e => (Fin.snoc e.1 0, e.2))
    (fun e => Prod.ext (funext fun i => by simp [Ambient.dropLast]) rfl)
    (fun e => by simp [Ambient.lastCoord])
    (u := (Pi.single (Fin.last r) 1, 0))
    (Prod.ext (funext fun i => by simp [Ambient.dropLast, Fin.castSucc_ne_last]) rfl)
    (by simp [Ambient.lastCoord]) hxM hx0 hF
  unfold verticalSpace
  rw [Total.image_dropLast_preimage M, hT]
  simp only [Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker]
  rfl

/-- Two families over open sets of the base that agree over the intersection glue. -/
theorem union {Ω₁ Ω₂ : Set ((Fin k → ℝ) × ExtSimplex l)} {M₁ M₂ : Set (Total r k l)}
    (h₁ : IsFamily d Ω₁ M₁) (h₂ : IsFamily d Ω₂ M₂) (ho₁ : IsOpen Ω₁) (ho₂ : IsOpen Ω₂)
    (e : M₁ ∩ Prod.snd ⁻¹' Ω₂ = M₂ ∩ Prod.snd ⁻¹' Ω₁) :
    IsFamily d (Ω₁ ∪ Ω₂) (M₁ ∪ M₂) ∧ (M₁ ∪ M₂) ∩ Prod.snd ⁻¹' Ω₁ = M₁ ∧
      (M₁ ∪ M₂) ∩ Prod.snd ⁻¹' Ω₂ = M₂ := by
  have e₁ : (M₁ ∪ M₂) ∩ Prod.snd ⁻¹' Ω₁ = M₁ := by
    ext x
    constructor
    · rintro ⟨hx | hx, hΩ⟩
      · exact hx
      · exact ((Set.ext_iff.1 e x).2 ⟨hx, hΩ⟩).1
    · exact fun hx => ⟨.inl hx, h₁.mem_domain x hx⟩
  have e₂ : (M₁ ∪ M₂) ∩ Prod.snd ⁻¹' Ω₂ = M₂ := by
    ext x
    constructor
    · rintro ⟨hx | hx, hΩ⟩
      · exact ((Set.ext_iff.1 e x).1 ⟨hx, hΩ⟩).1
      · exact hx
    · exact fun hx => ⟨.inr hx, h₂.mem_domain x hx⟩
  refine ⟨⟨?_, ?_, ?_⟩, e₁, e₂⟩
  · rintro x (hx | hx)
    · exact .inl (h₁.mem_domain x hx)
    · exact .inr (h₂.mem_domain x hx)
  · intro K hK hKc
    obtain ⟨K₁, K₂, hK₁, hK₂, hK₁s, hK₂s, rfl⟩ := hKc.binary_compact_cover ho₁ ho₂ hK
    have : (M₁ ∪ M₂) ∩ Prod.snd ⁻¹' (K₁ ∪ K₂) =
        (M₁ ∩ Prod.snd ⁻¹' K₁) ∪ (M₂ ∩ Prod.snd ⁻¹' K₂) := by
      ext x
      constructor
      · rintro ⟨hx, hxK | hxK⟩
        · exact .inl ⟨(Set.ext_iff.1 e₁ x).1 ⟨hx, hK₁s hxK⟩, hxK⟩
        · exact .inr ⟨(Set.ext_iff.1 e₂ x).1 ⟨hx, hK₂s hxK⟩, hxK⟩
      · rintro (⟨hx, hxK⟩ | ⟨hx, hxK⟩)
        · exact ⟨.inl hx, .inl hxK⟩
        · exact ⟨.inr hx, .inr hxK⟩
    rw [this]
    exact (h₁.isCompact_inter K₁ hK₁s hK₁).union (h₂.isCompact_inter K₂ hK₂s hK₂)
  · rintro x (hx | hx)
    · obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_of_isOpen r ho₁
      refine (h₁.submersion x hx).congr_inter hWo ((hW x).2 (h₁.mem_domain x hx)) ?_
      rw [← image_inter_domain hW, ← image_inter_domain hW, e₁]
      exact congrArg _ (Set.inter_eq_left.2 h₁.mem_domain)
    · obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_of_isOpen r ho₂
      refine (h₂.submersion x hx).congr_inter hWo ((hW x).2 (h₂.mem_domain x hx)) ?_
      rw [← image_inter_domain hW, ← image_inter_domain hW, e₂]
      exact congrArg _ (Set.inter_eq_left.2 h₂.mem_domain)

end IsFamily

/-- A linear isomorphism from a subspace is one from every subspace equal to it, with the same
values. -/
theorem exists_linearEquiv_of_eq {A B : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommMonoid B]
    [Module ℝ B] {V W : Submodule ℝ A} (h : V = W) (L : W ≃ₗ[ℝ] B) :
    ∃ L' : V ≃ₗ[ℝ] B, ∀ v : V, L' v = L ⟨v.1, h ▸ v.2⟩ := by
  subst h
  exact ⟨L, fun _ => rfl⟩

variable {X : Type} {F : Type} {E : X → Type}

/-- The map of graph spaces over the map of extended simplices given by `P`. -/
def reparamGraph (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ) (hP : ∀ x, ∑ j, P x j = ∑ i, x i)
    (z : GraphInf F E k m) : GraphInf F E k l :=
  (((z.1.1.1, z.1.1.2.1, ExtSimplex.reparam P hP z.1.1.2.2), z.1.2), z.2)

/-- The graph determines the values of the map. -/
theorem bundleGraph_apply {f : verticalBundle M → TotalSpace F E} {q : verticalBundle M}
    {e : TotalSpace F E}
    (h : ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), e) ∈ bundleGraph f) : f q = e := by
  obtain ⟨q', hq'⟩ := h
  have hv : (extendZero r q'.1.2.1, q'.1.2.2) = (extendZero r q.1.2.1, q.1.2.2) :=
    congrArg (fun y => y.1.2) hq'
  have : q' = q := Subtype.ext (Prod.ext
    (Total.toInf_injective (congrArg (fun y => y.1.1) hq'))
    (Prod.ext (extendZero_injective r (congrArg Prod.fst hv))
      (congrArg Prod.snd hv :)))
  exact this ▸ congrArg Prod.snd hq'

/-- The points under a graph are the points of the family. -/
theorem image_bundleGraph (f : verticalBundle M → TotalSpace F E) :
    (fun z : GraphInf F E k l => z.1.1) '' bundleGraph f = Total.toInf '' M := by
  ext y
  constructor
  · rintro ⟨z, ⟨q, rfl⟩, rfl⟩
    exact ⟨q.1.1, q.2.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, rfl⟩

namespace IsStructuredFamily

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  {G : Set (GraphInf F E k l)}

/-- The empty set is a structured family. -/
theorem empty (Ω : Set ((Fin k → ℝ) × ExtSimplex l)) :
    IsStructuredFamily F E d Ω (∅ : Set (GraphInf F E k l)) := by
  have h0 : IsEmpty (verticalBundle (∅ : Set (Total 0 k l))) := ⟨fun q => q.2.1.elim⟩
  refine fun _ => ⟨Set.univ, isOpen_univ, trivial, 0, ∅, fun q => isEmptyElim q,
    ⟨fun _ h => h.elim, fun _ _ _ => by simp, fun _ h => h.elim⟩,
    ⟨⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩,
      fun x => x.2.elim⟩, ?_⟩
  rw [Set.empty_inter, bundleGraph, Set.range_eq_empty_iff]
  exact h0

/-- A family with a bundle map is cut down to its part over an open set of the base. -/
theorem exists_inter {M : Set (Total r k l)} {f : verticalBundle M → TotalSpace F E}
    (hM : IsFamily d Ω M) (hf : IsBundleMap F M f) {O : Set ((Fin k → ℝ) × ExtSimplex l)}
    (hO : IsOpen O) :
    ∃ (M' : Set (Total r k l)) (f' : verticalBundle M' → TotalSpace F E),
      IsFamily d (Ω ∩ O) M' ∧ IsBundleMap F M' f' ∧
        bundleGraph f' = bundleGraph f ∩ {z | z.1.1.2 ∈ O} := by
  obtain ⟨hf, hL⟩ := hf
  have hv : ∀ x ∈ M ∩ Prod.snd ⁻¹' O, verticalSpace (M ∩ Prod.snd ⁻¹' O) x = verticalSpace M x :=
    fun x hx => verticalSpace_inter_domain M hO hx.2
  let φ : verticalBundle (M ∩ Prod.snd ⁻¹' O) → verticalBundle M := fun q =>
    ⟨q.1, q.2.1.1, hv q.1.1 q.2.1 ▸ q.2.2⟩
  have hφ : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
  refine ⟨_, f ∘ φ, hM.inter hO, ⟨hf.comp hφ, fun x => ?_⟩, ?_⟩
  · obtain ⟨b, L, hLb⟩ := hL ⟨x.1, x.2.1⟩
    obtain ⟨L', hL'⟩ := exists_linearEquiv_of_eq (hv x.1 x.2) L
    exact ⟨b, L', fun v => (hLb ⟨v.1, hv x.1 x.2 ▸ v.2⟩).trans (congrArg _ (hL' v).symm)⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨φ q, rfl⟩, q.2.1.2⟩
    · rintro ⟨⟨q, rfl⟩, hz⟩
      exact ⟨⟨q.1, ⟨q.2.1, hz⟩, (hv q.1.1 ⟨q.2.1, hz⟩).symm ▸ q.2.2⟩, rfl⟩

/-- A structured family is cut down to an open subset of its base. -/
theorem restrict (h : IsStructuredFamily F E d Ω G) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsStructuredFamily F E d Ω' (G ∩ {z | z.1.1.2 ∈ Ω'}) := fun s => by
  obtain ⟨U, hU, hs, r, M, f, hM, hf, hG⟩ := h s
  obtain ⟨M', f', hM', hf', hG'⟩ := exists_inter hM hf hΩ'
  refine ⟨U, hU, hs, r, M', f', ?_, hf', ?_⟩
  · rwa [Set.inter_right_comm, Set.inter_eq_right.2 hsub] at hM'
  · rw [hG', hG, Set.inter_right_comm]

/-- A family in one `ℝ^r` with a bundle map gives a structured family. -/
theorem of_isFamily {M : Set (Total r k l)} {f : verticalBundle M → TotalSpace F E}
    (hM : IsFamily d Ω M) (hf : IsBundleMap F M f) (hG : bundleGraph f = G) :
    IsStructuredFamily F E d Ω G := fun _ =>
  ⟨Set.univ, isOpen_univ, trivial, r, M, f, by simpa using hM, hf, by simpa using hG⟩

/-- Near each parameter a structured family is the graph of one family with a bundle map. -/
theorem exists_local (h : IsStructuredFamily F E d Ω G) (s : ExtSimplex l) :
    ∃ U : Set (ExtSimplex l), IsOpen U ∧ s ∈ U ∧
      ∃ (r : ℕ) (M : Set (Total r k l)) (f : verticalBundle M → TotalSpace F E),
        IsFamily d (Ω ∩ Prod.snd ⁻¹' U) M ∧ IsBundleMap F M f ∧
          bundleGraph f = G ∩ {z | z.1.1.2.2 ∈ U} :=
  h s

/-- A construction that turns one family with a bundle map over an open set of parameters into one
over the same parameters turns structured families into structured families. -/
theorem of_forall_local {X' : Type} {F' : Type} {E' : X' → Type} [∀ x, AddCommGroup (E' x)]
    [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')] {d' : ℕ}
    {Ω' : Set ((Fin k → ℝ) × ExtSimplex l)} {G' : Set (GraphInf F' E' k l)}
    (h : IsStructuredFamily F E d Ω G)
    (H : ∀ U : Set (ExtSimplex l), IsOpen U → ∀ (r : ℕ) (M : Set (Total r k l))
      (f : verticalBundle M → TotalSpace F E), IsFamily d (Ω ∩ Prod.snd ⁻¹' U) M →
      IsBundleMap F M f → bundleGraph f = G ∩ {z | z.1.1.2.2 ∈ U} →
      ∃ (r' : ℕ) (M' : Set (Total r' k l)) (f' : verticalBundle M' → TotalSpace F' E'),
        IsFamily d' (Ω' ∩ Prod.snd ⁻¹' U) M' ∧ IsBundleMap F' M' f' ∧
          bundleGraph f' = G' ∩ {z | z.1.1.2.2 ∈ U}) :
    IsStructuredFamily F' E' d' Ω' G' := fun s => by
  obtain ⟨U, hU, hs, r, M, f, hM, hf, hG⟩ := h s
  exact ⟨U, hU, hs, H U hU r M f hM hf hG⟩

/-- A structured family lies over its base. -/
theorem mem_domain (h : IsStructuredFamily F E d Ω G) {z : GraphInf F E k l} (hz : z ∈ G) :
    z.1.1.2 ∈ Ω := by
  obtain ⟨U, -, hs, r, M, f, hM, -, hG⟩ := h z.1.1.2.2
  obtain ⟨q, rfl⟩ := (Set.ext_iff.1 hG z).2 ⟨hz, hs⟩
  exact (hM.mem_domain _ q.2.1).1

/-- A family with a bundle map is pulled back along the map of extended simplices of a smooth
map of the simplex coordinates that preserves their sum. -/
theorem exists_reparam {P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ} (hPs : ContDiff ℝ ∞ P)
    (hP : ∀ x, ∑ j, P x j = ∑ i, x i) {M : Set (Total r k l)}
    {g : verticalBundle M → TotalSpace F E} (hM : IsFamily d Ω M) (hg : IsBundleMap F M g) :
    ∃ (M' : Set (Total r k m)) (g' : verticalBundle M' → TotalSpace F E),
      IsFamily d {q | (q.1, ExtSimplex.reparam P hP q.2) ∈ Ω} M' ∧ IsBundleMap F M' g' ∧
        bundleGraph g' = reparamGraph P hP ⁻¹' bundleGraph g := by
  obtain ⟨hg, hL⟩ := hg
  have hv : ∀ x ∈ Total.reparam P hP ⁻¹' M,
      verticalSpace (Total.reparam P hP ⁻¹' M) x = verticalSpace M (Total.reparam P hP x) :=
    fun x hx => hM.verticalSpace_reparam hPs hP hx
  let φ : verticalBundle (Total.reparam P hP ⁻¹' M) → verticalBundle M := fun q =>
    ⟨(Total.reparam P hP q.1.1, q.1.2), q.2.1, hv q.1.1 q.2.1 ▸ q.2.2⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    (((Total.continuous_reparam hPs.continuous hP).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  refine ⟨_, g ∘ φ, hM.reparam hPs hP, ⟨hg.comp hφ, fun x => ?_⟩, ?_⟩
  · obtain ⟨b, L, hLb⟩ := hL ⟨Total.reparam P hP x.1, x.2⟩
    obtain ⟨L', hL'⟩ := exists_linearEquiv_of_eq (hv x.1 x.2) L
    exact ⟨b, L', fun v => (hLb ⟨v.1, hv x.1 x.2 ▸ v.2⟩).trans (congrArg _ (hL' v).symm)⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨φ q, rfl⟩
    · intro hz
      obtain ⟨q, hq⟩ := hz
      have h1 : q.1.1.toInf =
          ((z.1.1.1, z.1.1.2.1, ExtSimplex.reparam P hP z.1.1.2.2) : TotalInf k l) :=
        congrArg (fun y => y.1.1) hq
      have h2 : (extendZero r q.1.2.1, q.1.2.2) = z.1.2 := congrArg (fun y => y.1.2) hq
      have h3 : g q = z.2 := congrArg Prod.snd hq
      have hx : Total.reparam P hP (q.1.1.1, z.1.1.2) = q.1.1 :=
        Prod.ext rfl (congrArg Prod.snd h1).symm
      have hxM : Total.reparam P hP (q.1.1.1, z.1.1.2) ∈ M := hx ▸ q.2.1
      refine ⟨⟨((q.1.1.1, z.1.1.2), q.1.2), hxM, by rw [hv _ hxM, hx]; exact q.2.2⟩, ?_⟩
      refine Prod.ext (Prod.ext ?_ h2) ?_
      · exact Prod.ext (congrArg Prod.fst h1 :) rfl
      · rw [← h3]
        exact congrArg g (Subtype.ext (Prod.ext hx rfl))

/-- A structured family is pulled back along the map of extended simplices of a smooth map of
the simplex coordinates that preserves their sum. -/
theorem reparam (h : IsStructuredFamily F E d Ω G) {P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ}
    (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) :
    IsStructuredFamily F E d {q | (q.1, ExtSimplex.reparam P hP q.2) ∈ Ω}
      (reparamGraph P hP ⁻¹' G) := fun s => by
  obtain ⟨U, hU, hs, r, M, g, hM, hg, hG⟩ := h (ExtSimplex.reparam P hP s)
  obtain ⟨M', g', hM', hg', hG'⟩ := exists_reparam hPs hP hM hg
  exact ⟨ExtSimplex.reparam P hP ⁻¹' U,
    hU.preimage (Continuous.subtype_mk (hPs.continuous.comp continuous_subtype_val) _), hs,
    r, M', g', hM', hg', by rw [hG', hG]; rfl⟩

/-- A structured family is pulled back along a map of extended simplices. -/
theorem pullback (h : IsStructuredFamily F E d Ω G) (f : Fin (m + 1) → Fin (l + 1)) :
    IsStructuredFamily F E d {q | (q.1, ExtSimplex.map f q.2) ∈ Ω} (GraphInf.map f ⁻¹' G) :=
  h.reparam (ExtSimplex.pushforward f).contDiff (ExtSimplex.sum_pushforward f)

/-- A family with a bundle map in `ℝ^r` is realised in `ℝ^(r+1)`. -/
theorem exists_stabilize {M : Set (Total r k l)} {f : verticalBundle M → TotalSpace F E}
    (hM : IsFamily d Ω M) (hf : IsBundleMap F M f) :
    ∃ (M' : Set (Total (r + 1) k l)) (f' : verticalBundle M' → TotalSpace F E),
      IsFamily d Ω M' ∧ IsBundleMap F M' f' ∧ bundleGraph f' = bundleGraph f := by
  obtain ⟨hfc, hL⟩ := hf
  let φ : verticalBundle {x : Total (r + 1) k l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0} →
      verticalBundle M := fun q =>
    ⟨(q.1.1.dropLast, (fun i => q.1.2.1 i.castSucc, q.1.2.2)), q.2.1.1,
      ((hM.mem_verticalSpace_stabilize q.2.1 q.1.2).1 q.2.2).1⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact (Total.continuous_dropLast.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (((continuous_pi fun i : Fin r => (continuous_apply i.castSucc).comp continuous_fst).prodMk
        continuous_snd).comp (continuous_snd.comp continuous_subtype_val))
  refine ⟨_, f ∘ φ, hM.stabilize, ⟨hfc.comp hφ, fun x => ?_⟩, ?_⟩
  · obtain ⟨b, L, hLb⟩ := hL ⟨x.1.dropLast, x.2.1⟩
    let T : verticalSpace {x : Total (r + 1) k l | x.dropLast ∈ M ∧ x.1 (Fin.last r) = 0} x.1
        ≃ₗ[ℝ] verticalSpace M x.1.dropLast :=
      { toFun := fun v => ⟨(fun i => v.1.1 i.castSucc, v.1.2),
          ((hM.mem_verticalSpace_stabilize x.2 v.1).1 v.2).1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨(Fin.snoc w.1.1 0, w.1.2),
          (hM.mem_verticalSpace_stabilize x.2 _).2 ⟨by simp, by simp⟩⟩
        left_inv := fun v => Subtype.ext (Prod.ext (funext fun i => Fin.lastCases
          (by simpa using ((hM.mem_verticalSpace_stabilize x.2 v.1).1 v.2).2.symm)
          (fun i => by simp) i) rfl)
        right_inv := fun w => Subtype.ext (Prod.ext (funext fun i => by simp) rfl) }
    exact ⟨b, T.trans L, fun v => hLb (T v)⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨φ q, Prod.ext (Prod.ext (Prod.ext (extendZero_succ _ q.2.1.2).symm rfl)
        (Prod.ext (extendZero_succ _
          ((hM.mem_verticalSpace_stabilize q.2.1 q.1.2).1 q.2.2).2).symm rfl)) rfl⟩
    · rintro ⟨q, rfl⟩
      have hd : Total.dropLast ((Fin.snoc q.1.1.1 0 : Fin (r + 1) → ℝ), q.1.1.2) = q.1.1 :=
        Prod.ext (funext fun i => by simp [Total.dropLast]) rfl
      have hxM : Total.dropLast ((Fin.snoc q.1.1.1 0 : Fin (r + 1) → ℝ), q.1.1.2) ∈ M ∧
          (Fin.snoc q.1.1.1 0 : Fin (r + 1) → ℝ) (Fin.last r) = 0 :=
        ⟨hd.symm ▸ q.2.1, by simp⟩
      have hvd : ((fun i => (Fin.snoc q.1.2.1 0 : Fin (r + 1) → ℝ) i.castSucc, q.1.2.2) :
          (Fin r → ℝ) × (Fin k → ℝ)) = q.1.2 := Prod.ext (funext fun i => by simp) rfl
      refine ⟨⟨(((Fin.snoc q.1.1.1 0 : Fin (r + 1) → ℝ), q.1.1.2),
        ((Fin.snoc q.1.2.1 0 : Fin (r + 1) → ℝ), q.1.2.2)), hxM,
          (hM.mem_verticalSpace_stabilize hxM _).2
            ⟨by rw [hvd, hd]; exact q.2.2, by simp⟩⟩, ?_⟩
      have hs : ∀ v : Fin r → ℝ, extendZero (r + 1) (Fin.snoc v 0) = extendZero r v := fun v => by
        rw [extendZero_succ _ (by simp)]
        exact congrArg (extendZero r) (funext fun i => by simp)
      refine Prod.ext (Prod.ext (Prod.ext (hs _) rfl) (Prod.ext (hs _) rfl)) ?_
      exact congrArg f (Subtype.ext (Prod.ext hd hvd))

/-- A family with a bundle map in `ℝ^r` is realised in `ℝ^s` for all `s ≥ r`. -/
theorem exists_isFamily_ge {M : Set (Total r k l)} {f : verticalBundle M → TotalSpace F E}
    (hM : IsFamily d Ω M) (hf : IsBundleMap F M f) (s : ℕ) (hs : r ≤ s) :
    ∃ (M' : Set (Total s k l)) (f' : verticalBundle M' → TotalSpace F E),
      IsFamily d Ω M' ∧ IsBundleMap F M' f' ∧ bundleGraph f' = bundleGraph f := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨M, f, hM, hf, rfl⟩
  | succ s _ ih =>
    obtain ⟨M', f', hM', hf', hG'⟩ := ih
    obtain ⟨M'', f'', hM'', hf'', hG''⟩ := exists_stabilize hM' hf'
    exact ⟨M'', f'', hM'', hf'', hG''.trans hG'⟩

/-- Two families with bundle maps over open sets whose graphs are the parts of one set of the
graph space glue. -/
theorem exists_union {r₁ r₂ : ℕ} {Ω₁ Ω₂ : Set ((Fin k → ℝ) × ExtSimplex l)} (ho₁ : IsOpen Ω₁)
    (ho₂ : IsOpen Ω₂) {N₁ : Set (Total r₁ k l)} {g₁ : verticalBundle N₁ → TotalSpace F E}
    (hN₁ : IsFamily d Ω₁ N₁) (hg₁ : IsBundleMap F N₁ g₁)
    (h₁ : bundleGraph g₁ = G ∩ {z | z.1.1.2 ∈ Ω₁})
    {N₂ : Set (Total r₂ k l)} {g₂ : verticalBundle N₂ → TotalSpace F E}
    (hN₂ : IsFamily d Ω₂ N₂) (hg₂ : IsBundleMap F N₂ g₂)
    (h₂ : bundleGraph g₂ = G ∩ {z | z.1.1.2 ∈ Ω₂}) (hG : ∀ z ∈ G, z.1.1.2 ∈ Ω₁ ∪ Ω₂) :
    ∃ (M : Set (Total (max r₁ r₂) k l)) (f : verticalBundle M → TotalSpace F E),
      IsFamily d (Ω₁ ∪ Ω₂) M ∧ IsBundleMap F M f ∧ bundleGraph f = G := by
  generalize hr : max r₁ r₂ = r
  obtain ⟨M₁, f₁, hM₁, ⟨hc₁, hL₁⟩, hG₁⟩ :=
    exists_isFamily_ge hN₁ hg₁ r ((le_max_left r₁ r₂).trans hr.le)
  obtain ⟨M₂, f₂, hM₂, ⟨hc₂, hL₂⟩, hG₂⟩ :=
    exists_isFamily_ge hN₂ hg₂ r ((le_max_right r₁ r₂).trans hr.le)
  rw [h₁] at hG₁
  rw [h₂] at hG₂
  have hI : ∀ (M : Set (Total r k l)) (f : verticalBundle M → TotalSpace F E)
      (Ω : Set ((Fin k → ℝ) × ExtSimplex l)), bundleGraph f = G ∩ {z | z.1.1.2 ∈ Ω} →
      ∀ x : Total r k l, x ∈ M ↔
        x.toInf ∈ (fun z : GraphInf F E k l => z.1.1) '' G ∧ x.2 ∈ Ω := by
    intro M f Ω hf x
    rw [← Total.toInf_injective.mem_set_image (s := M), ← image_bundleGraph f, hf]
    constructor
    · rintro ⟨z, ⟨hzG, hzΩ⟩, hzx⟩
      have hz2 : z.1.1.2 = x.2 := congrArg Prod.snd hzx
      exact ⟨⟨z, hzG, hzx⟩, hz2 ▸ hzΩ⟩
    · rintro ⟨⟨z, hzG, hzx⟩, hxΩ⟩
      have hz2 : z.1.1.2 = x.2 := congrArg Prod.snd hzx
      refine ⟨z, ⟨hzG, ?_⟩, hzx⟩
      change z.1.1.2 ∈ Ω
      rw [hz2]
      exact hxΩ
  have hagree : M₁ ∩ Prod.snd ⁻¹' Ω₂ = M₂ ∩ Prod.snd ⁻¹' Ω₁ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, hI M₁ f₁ Ω₁ hG₁ x, hI M₂ f₂ Ω₂ hG₂ x]
    tauto
  obtain ⟨hM, e₁, e₂⟩ := hM₁.union hM₂ ho₁ ho₂ hagree
  set M := M₁ ∪ M₂
  have hv₁ : ∀ x ∈ M₁, verticalSpace M x = verticalSpace M₁ x := fun x hx => by
    conv_rhs => rw [← e₁]
    exact (verticalSpace_inter_domain M ho₁ (hM₁.mem_domain x hx)).symm
  have hv₂ : ∀ x ∈ M₂, verticalSpace M x = verticalSpace M₂ x := fun x hx => by
    conv_rhs => rw [← e₂]
    exact (verticalSpace_inter_domain M ho₂ (hM₂.mem_domain x hx)).symm
  have hex : ∀ q : verticalBundle M, ∃ e : TotalSpace F E,
      ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), e) ∈ G := by
    intro q
    rcases q.2.1 with hx | hx
    · refine ⟨f₁ ⟨q.1, hx, hv₁ _ hx ▸ q.2.2⟩, ?_⟩
      exact ((Set.ext_iff.1 hG₁ _).1 ⟨⟨q.1, hx, hv₁ _ hx ▸ q.2.2⟩, rfl⟩).1
    · refine ⟨f₂ ⟨q.1, hx, hv₂ _ hx ▸ q.2.2⟩, ?_⟩
      exact ((Set.ext_iff.1 hG₂ _).1 ⟨⟨q.1, hx, hv₂ _ hx ▸ q.2.2⟩, rfl⟩).1
  choose g hg using hex
  have hgv₁ : ∀ (q : verticalBundle M) (hx : q.1.1 ∈ M₁),
      g q = f₁ ⟨q.1, hx, hv₁ _ hx ▸ q.2.2⟩ := fun q hx => by
    refine (bundleGraph_apply (q := ⟨q.1, hx, hv₁ _ hx ▸ q.2.2⟩) ?_).symm
    rw [hG₁]
    exact ⟨hg q, hM₁.mem_domain _ hx⟩
  have hgv₂ : ∀ (q : verticalBundle M) (hx : q.1.1 ∈ M₂),
      g q = f₂ ⟨q.1, hx, hv₂ _ hx ▸ q.2.2⟩ := fun q hx => by
    refine (bundleGraph_apply (q := ⟨q.1, hx, hv₂ _ hx ▸ q.2.2⟩) ?_).symm
    rw [hG₂]
    exact ⟨hg q, hM₂.mem_domain _ hx⟩
  have hloc : ∀ (Ω : Set ((Fin k → ℝ) × ExtSimplex l)) (N : Set (Total r k l))
      (hN : ∀ x ∈ N, verticalSpace M x = verticalSpace N x) (f : verticalBundle N → TotalSpace F E),
      Continuous f → IsOpen Ω → (∀ x, x ∈ N ↔ x ∈ M ∧ x.2 ∈ Ω) →
      (∀ (q : verticalBundle M) (hx : q.1.1 ∈ N), g q = f ⟨q.1, hx, hN _ hx ▸ q.2.2⟩) →
      ContinuousOn g {q | q.1.1.2 ∈ Ω} := by
    intro Ω N hN f hf hΩ hiff hgf
    rw [continuousOn_iff_continuous_domRestrict]
    have hqN : ∀ q : {q : verticalBundle M | q.1.1.2 ∈ Ω}, q.1.1.1 ∈ N :=
      fun q => (hiff _).2 ⟨q.1.2.1, q.2⟩
    have hj : Continuous fun q : {q : verticalBundle M | q.1.1.2 ∈ Ω} =>
        (⟨q.1.1, hqN q, hN _ (hqN q) ▸ q.1.2.2⟩ : verticalBundle N) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    exact (hf.comp hj).congr fun q => (hgf q.1 (hqN q)).symm
  have hoΩ : ∀ {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}, IsOpen Ω →
      IsOpen {q : verticalBundle M | q.1.1.2 ∈ Ω} := fun hΩ =>
    hΩ.preimage (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  refine ⟨M, g, hM, ⟨continuous_iff_continuousAt.2 fun q => ?_, fun x => ?_⟩, ?_⟩
  · rcases hM.mem_domain _ q.2.1 with hq | hq
    · exact (hloc Ω₁ M₁ hv₁ f₁ hc₁ ho₁
        (fun x => by rw [← e₁]; rfl) hgv₁).continuousAt ((hoΩ ho₁).mem_nhds hq)
    · exact (hloc Ω₂ M₂ hv₂ f₂ hc₂ ho₂
        (fun x => by rw [← e₂]; rfl) hgv₂).continuousAt ((hoΩ ho₂).mem_nhds hq)
  · rcases x.2 with hx | hx
    · obtain ⟨b, L, hLb⟩ := hL₁ ⟨x.1, hx⟩
      obtain ⟨L', hL'⟩ := exists_linearEquiv_of_eq (hv₁ x.1 hx) L
      exact ⟨b, L', fun v => (hgv₁ _ hx).trans
        ((hLb ⟨v.1, hv₁ x.1 hx ▸ v.2⟩).trans (congrArg _ (hL' v).symm))⟩
    · obtain ⟨b, L, hLb⟩ := hL₂ ⟨x.1, hx⟩
      obtain ⟨L', hL'⟩ := exists_linearEquiv_of_eq (hv₂ x.1 hx) L
      exact ⟨b, L', fun v => (hgv₂ _ hx).trans
        ((hLb ⟨v.1, hv₂ x.1 hx ▸ v.2⟩).trans (congrArg _ (hL' v).symm))⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact hg q
    · intro hz
      rcases hG z hz with hzΩ | hzΩ
      · obtain ⟨q, hq⟩ := (Set.ext_iff.1 hG₁ z).2 ⟨hz, hzΩ⟩
        refine ⟨⟨q.1, .inl q.2.1, (hv₁ _ q.2.1).symm ▸ q.2.2⟩, ?_⟩
        rw [← hq]
        exact Prod.ext rfl (hgv₁ _ q.2.1)
      · obtain ⟨q, hq⟩ := (Set.ext_iff.1 hG₂ z).2 ⟨hz, hzΩ⟩
        refine ⟨⟨q.1, .inr q.2.1, (hv₂ _ q.2.1).symm ▸ q.2.2⟩, ?_⟩
        rw [← hq]
        exact Prod.ext rfl (hgv₂ _ q.2.1)

/-- Structured families over two open sets which are the parts of one set of the graph space
glue to a structured family over the union. -/
theorem union {Ω₁ Ω₂ : Set ((Fin k → ℝ) × ExtSimplex l)} (ho₁ : IsOpen Ω₁) (ho₂ : IsOpen Ω₂)
    (h₁ : IsStructuredFamily F E d Ω₁ (G ∩ {z | z.1.1.2 ∈ Ω₁}))
    (h₂ : IsStructuredFamily F E d Ω₂ (G ∩ {z | z.1.1.2 ∈ Ω₂}))
    (hG : ∀ z ∈ G, z.1.1.2 ∈ Ω₁ ∪ Ω₂) : IsStructuredFamily F E d (Ω₁ ∪ Ω₂) G := fun s => by
  obtain ⟨U₁, hU₁, hs₁, r₁, N₁, g₁, hN₁, hg₁, e₁⟩ := h₁ s
  obtain ⟨U₂, hU₂, hs₂, r₂, N₂, g₂, hN₂, hg₂, e₂⟩ := h₂ s
  have hO : IsOpen (Prod.snd ⁻¹' (U₁ ∩ U₂) : Set ((Fin k → ℝ) × ExtSimplex l)) :=
    (hU₁.inter hU₂).preimage continuous_snd
  obtain ⟨P₁, p₁, hP₁, hp₁, d₁⟩ := exists_inter hN₁ hg₁ hO
  obtain ⟨P₂, p₂, hP₂, hp₂, d₂⟩ := exists_inter hN₂ hg₂ hO
  rw [Set.inter_assoc, ← Set.preimage_inter, ← Set.inter_assoc, Set.inter_self] at hP₁
  rw [Set.inter_assoc, ← Set.preimage_inter, Set.inter_left_comm, Set.inter_self] at hP₂
  obtain ⟨M, f, hM, hf, e⟩ := exists_union (G := G ∩ {z | z.1.1.2.2 ∈ U₁ ∩ U₂})
    (ho₁.inter hO) (ho₂.inter hO) hP₁ hp₁
    (by rw [d₁, e₁]; ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto)
    hP₂ hp₂
    (by rw [d₂, e₂]; ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto)
    fun z hz => (hG z hz.1).imp (fun h => ⟨h, hz.2⟩) fun h => ⟨h, hz.2⟩
  exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hs₁, hs₂⟩, _, M, f, Set.union_inter_distrib_right .. ▸ hM, hf, e⟩

/-- Over the point a structured family is the graph of one family with a bundle map. -/
theorem exists_isFamily_zero {Ω : Set ((Fin k → ℝ) × ExtSimplex 0)} {G : Set (GraphInf F E k 0)}
    (h : IsStructuredFamily F E d Ω G) :
    ∃ (r : ℕ) (M : Set (Total r k 0)) (f : verticalBundle M → TotalSpace F E),
      IsFamily d Ω M ∧ IsBundleMap F M f ∧ bundleGraph f = G := by
  obtain ⟨U, -, hs, r, M, f, hM, hf, hG⟩ := h (ExtSimplex.vertex 0)
  obtain rfl : U = Set.univ :=
    Set.eq_univ_of_forall fun s => Subsingleton.elim (ExtSimplex.vertex 0) s ▸ hs
  exact ⟨r, M, f, by simpa using hM, hf, by simpa using hG⟩

/-- Over an open neighbourhood of a compact set of parameters a structured family over an open
base is the graph of one family with a bundle map. -/
theorem exists_of_isCompact (h : IsStructuredFamily F E d Ω G) (hΩ : IsOpen Ω)
    {K : Set (ExtSimplex l)} (hK : IsCompact K) :
    ∃ U : Set (ExtSimplex l), IsOpen U ∧ K ⊆ U ∧
      ∃ (r : ℕ) (M : Set (Total r k l)) (f : verticalBundle M → TotalSpace F E),
        IsFamily d (Ω ∩ Prod.snd ⁻¹' U) M ∧ IsBundleMap F M f ∧
          bundleGraph f = G ∩ {z | z.1.1.2.2 ∈ U} := by
  refine hK.induction_on ?_ ?_ ?_ fun s _ => ?_
  · obtain ⟨U, hU, -, r, M, f, hM, hf, hG⟩ := h.exists_local (ExtSimplex.vertex 0)
    obtain ⟨M', f', hM', hf', hG'⟩ := exists_inter hM hf isOpen_empty
    exact ⟨∅, isOpen_empty, subset_rfl, r, M', f', by simpa using hM', hf', by simpa using hG'⟩
  · rintro S T hST ⟨U, hU, hTU, data⟩
    exact ⟨U, hU, hST.trans hTU, data⟩
  · rintro S T ⟨U₁, hU₁, hS, r₁, M₁, f₁, hM₁, hf₁, e₁⟩ ⟨U₂, hU₂, hT, r₂, M₂, f₂, hM₂, hf₂, e₂⟩
    obtain ⟨M, f, hM, hf, e⟩ := exists_union (G := G ∩ {z | z.1.1.2.2 ∈ U₁ ∪ U₂})
      (hΩ.inter (hU₁.preimage continuous_snd)) (hΩ.inter (hU₂.preimage continuous_snd))
      hM₁ hf₁
      (by ext z; simp only [e₁, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_union]
          exact ⟨fun hz => ⟨⟨hz.1, .inl hz.2⟩, h.mem_domain hz.1, hz.2⟩,
            fun hz => ⟨hz.1.1, hz.2.2⟩⟩)
      hM₂ hf₂
      (by ext z; simp only [e₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_union]
          exact ⟨fun hz => ⟨⟨hz.1, .inr hz.2⟩, h.mem_domain hz.1, hz.2⟩,
            fun hz => ⟨hz.1.1, hz.2.2⟩⟩)
      fun z hz => hz.2.imp (fun h' => ⟨h.mem_domain hz.1, h'⟩) fun h' => ⟨h.mem_domain hz.1, h'⟩
    exact ⟨U₁ ∪ U₂, hU₁.union hU₂, Set.union_subset_union hS hT, _, M, f,
      by rwa [Set.preimage_union, Set.inter_union_distrib_left], hf, e⟩
  · obtain ⟨U, hU, hs, data⟩ := h.exists_local s
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hs), U, hU, subset_rfl, data⟩

end IsStructuredFamily

end CobordismProgram
