/-
Triangulations starred at a simplex of any dimension.
-/
import Canon.Bridge.Proofs.Pachner.CommonSubdivision
import Canon.Lemmas.SimplicialComplex.Pachner.Chains
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.StellarSubdivision

/-!
# Starring a triangulation at a simplex

A triangulation starred at a simplex `f` of any dimension, with the centre at the barycentre of
`f` as the new last vertex, is a triangulation of the same space: the exchange of `f` for the new
vertex. The map that shares the weight of the centre out over the vertices of `f` is linear, so
starring keeps the class `C¹`.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

* `DefectTQFT.starComplex`: the complex; `DefectTQFT.starTriangulation`: the triangulation.
* `DefectTQFT.isOfClass_starTriangulation`: its class.
-/

open Finset Pachner
open AbstractSimplicialComplex (closedFace stellarMap stellarInv)
open Canon.Stellar (baseFaces)
open scoped Manifold

noncomputable section

namespace DefectTQFT

variable {N : ℕ}

/-- The vertices of the old complex in a set of vertices of the starred one. -/
def oldPart (S : Finset (Fin (N + 1))) : Finset (Fin N) :=
  univ.filter fun i => i.castSucc ∈ S

theorem mem_oldPart {S : Finset (Fin (N + 1))} {i : Fin N} : i ∈ oldPart S ↔ i.castSucc ∈ S := by
  simp [oldPart]

/-- A set without the centre comes from the old vertices. -/
theorem image_oldPart {S : Finset (Fin (N + 1))} (h : Fin.last N ∉ S) :
    (oldPart S).image Fin.castSucc = S := by
  ext j
  refine Fin.lastCases (iff_of_false (by simp [Fin.castSucc_ne_last]) h) (fun i => ?_) j
  simp [mem_oldPart]

variable (K : AbstractSimplicialComplex (Fin N)) (f : Finset (Fin N))

/-- A finite complex with its empty face, seen among one vertex more. -/
theorem isFiniteComplex_rename_castSucc :
    IsFiniteComplex (rename Fin.castSucc (baseFaces K)) :=
  IsFiniteComplex.rename ⟨Canon.Stellar.empty_mem_baseFaces K,
    fun hs hts => (PreAbstractSimplicialComplex.isComplex_baseFaces K).mono hs hts,
    ⟨univ, fun _ _ => subset_univ _⟩⟩ _

/-- The complex starred at `f`, its centre the new last vertex: the exchange of `f` for it. -/
def starComplex (hf : f ∈ K.faces) (h2 : 1 < f.card) :
    AbstractSimplicialComplex (Fin (N + 1)) where
  faces := {S | S.Nonempty ∧
    S ∈ exchange (rename Fin.castSucc (baseFaces K)) (f.image Fin.castSucc) {Fin.last N}}
  isRelLowerSet_faces := fun _ hS => ⟨hS.1, fun _ hTS hT => ⟨hT,
    ((isFiniteComplex_rename_castSucc K).exchange
      ((card_pos.1 (by omega)).image _) _).mem_of_subset hS.2 hTS⟩⟩
  singleton_mem := fun j => ⟨singleton_nonempty j, fun h => by
      have := card_le_card h
      rw [card_image_of_injective _ (Fin.castSucc_injective N), card_singleton] at this
      omega, by
    refine Fin.lastCases (Or.inr ?_) (fun i => Or.inl ⟨{i}, Or.inr (K.singleton_mem i), by simp⟩) j
    exact ⟨f, Or.inr hf, by simp⟩⟩

variable {K f} {hf : f ∈ K.faces} {h2 : 1 < f.card}

/-- With the empty face it is the exchange. -/
theorem baseFaces_starComplex : baseFaces (starComplex K f hf h2) =
    exchange (rename Fin.castSucc (baseFaces K)) (f.image Fin.castSucc) {Fin.last N} := by
  have hne : (f.image Fin.castSucc).Nonempty := (card_pos.1 (by omega)).image _
  ext S
  refine ⟨fun hS => hS.elim (fun e => ?_) And.right,
    fun hS => S.eq_empty_or_nonempty.imp id fun h => ⟨h, hS⟩⟩
  exact e ▸ ((isFiniteComplex_rename_castSucc K).exchange hne _).empty_mem

/-- The faces: no face contains `f`, and one through the centre spans a face with `f`. -/
theorem mem_starComplex {S : Finset (Fin (N + 1))} :
    S ∈ (starComplex K f hf h2).faces ↔ S.Nonempty ∧ ¬f ⊆ oldPart S ∧
      if Fin.last N ∈ S then f ∪ oldPart S ∈ baseFaces K else oldPart S ∈ baseFaces K := by
  have hinj := Fin.castSucc_injective N
  refine and_congr_right fun _ => ?_
  have e₁ : f.image Fin.castSucc ⊆ S ↔ f ⊆ oldPart S :=
    image_subset_iff.trans
      ⟨fun h i hi => mem_oldPart.2 (h i hi), fun h i hi => mem_oldPart.1 (h hi)⟩
  have e₂ : f.image Fin.castSucc ∪ S \ {Fin.last N} = (f ∪ oldPart S).image Fin.castSucc := by
    rw [image_union]
    congr 1
    ext j
    refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun i => ?_) j
    simp [mem_oldPart, Fin.castSucc_ne_last]
  have hmem : ∀ t : Finset (Fin N),
      t.image Fin.castSucc ∈ rename Fin.castSucc (baseFaces K) ↔ t ∈ baseFaces K := fun t =>
    (image_injective hinj).mem_set_image
  rw [mem_exchange, e₁, e₂, hmem]
  refine and_congr_right fun _ => ?_
  split_ifs with hl
  · refine or_iff_right ?_
    rintro ⟨t, -, rfl⟩
    obtain ⟨i, -, hi⟩ := mem_image.1 hl
    exact Fin.castSucc_ne_last i hi
  · nth_rw 1 [← image_oldPart hl]
    rw [hmem]
    exact or_iff_left_of_imp fun h =>
      Canon.Stellar.isLowerSet_baseFaces K subset_union_right h

/-- Sharing out the weight of the centre keeps the total. -/
theorem sum_stellarMap (hne : f.Nonempty) (x : Fin (N + 1) → ℝ) :
    ∑ i, stellarMap f x i = ∑ j, x j := by
  have hc : (f.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  simp only [stellarMap, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hc, ← Fin.sum_univ_castSucc]

/-- The face that carries a face of the starred complex. -/
def carrierFace (f : Finset (Fin N)) (S : Finset (Fin (N + 1))) : Finset (Fin N) :=
  if Fin.last N ∈ S then f ∪ oldPart S else oldPart S

/-- The carrier of a face is a face. -/
theorem carrierFace_mem {S : Finset (Fin (N + 1))} (hS : S ∈ (starComplex K f hf h2).faces) :
    carrierFace f S ∈ K.faces := by
  obtain ⟨hne, -, hor⟩ := mem_starComplex.1 hS
  by_cases hl : Fin.last N ∈ S
  · rw [if_pos hl] at hor
    rw [carrierFace, if_pos hl]
    exact hor.resolve_left ((card_pos.1 (by omega : 0 < f.card)).mono subset_union_left).ne_empty
  · rw [if_neg hl] at hor
    rw [carrierFace, if_neg hl]
    refine hor.resolve_left (Finset.Nonempty.ne_empty ?_)
    rw [← image_oldPart hl] at hne
    exact image_nonempty.1 hne

/-- The linear map vanishes off the carrier. -/
theorem stellarMap_eq_zero {S : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : ∀ j, j ∉ S → x j = 0) {i : Fin N} (hi : i ∉ carrierFace f S) : stellarMap f x i = 0 := by
  unfold carrierFace at hi
  unfold stellarMap
  by_cases hl : Fin.last N ∈ S
  · rw [if_pos hl, mem_union, not_or] at hi
    rw [if_neg hi.1, hx _ fun h => hi.2 (mem_oldPart.2 h), add_zero]
  · rw [if_neg hl] at hi
    rw [hx _ fun h => hi (mem_oldPart.2 h), hx _ hl]
    simp

/-- The linear map carries a closed face into the closed face of its carrier. -/
theorem stellarMap_mem_closedFace (hne : f.Nonempty) {S : Finset (Fin (N + 1))}
    {x : Fin (N + 1) → ℝ} (hx : x ∈ closedFace S) :
    stellarMap f x ∈ closedFace (carrierFace f S) := by
  refine ⟨⟨fun i => ?_, (sum_stellarMap hne x).trans hx.1.2⟩,
    fun i hi => stellarMap_eq_zero hx.2 hi⟩
  unfold stellarMap
  split_ifs
  · exact add_nonneg (hx.1.1 _) (div_nonneg (hx.1.1 _) (Nat.cast_nonneg _))
  · rw [add_zero]
    exact hx.1.1 _

variable (K f hf h2) in
/-- The realisation of the starred complex is that of the complex, the centre at the barycentre
of `f`. -/
def starHomeomorph : (starComplex K f hf h2).stdRealization ≃ₜ K.stdRealization :=
  have hne : f.Nonempty := card_pos.1 (by omega)
  have hto : ∀ x ∈ (starComplex K f hf h2).stdRealization,
      stellarMap f x ∈ K.stdRealization ∧ f.inf' hne (fun i => x i.castSucc) = 0 := fun x hx => by
    obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.1 hx
    refine ⟨Set.mem_iUnion₂.2 ⟨_, carrierFace_mem hS, stellarMap_mem_closedFace hne hxS⟩, ?_⟩
    obtain ⟨i, hif, hi⟩ := not_subset.1 (mem_starComplex.1 hS).2.1
    refine le_antisymm ?_ ((le_inf'_iff hne _).2 fun j _ => hxS.1.1 _)
    exact (inf'_le (fun i => x i.castSucc) hif).trans_eq (hxS.2 _ fun h => hi (mem_oldPart.2 h))
  have hinv : ∀ y ∈ K.stdRealization, stellarInv f hne y ∈
      (starComplex K f hf h2).stdRealization := fun y hy => by
    classical
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
    set μ := f.inf' hne y
    have hμ0 : 0 ≤ μ := (le_inf'_iff hne _).2 fun i _ => hyt.1.1 i
    have hμle : ∀ i ∈ f, μ ≤ y i := fun i hi => inf'_le y hi
    set z := stellarInv f hne y with hz
    have hzi : ∀ i : Fin N, z i.castSucc = y i - if i ∈ f then μ else 0 := fun i => by
      simp [hz, stellarInv, μ]
    have hzl : z (Fin.last N) = f.card * μ := by simp [hz, stellarInv, μ]
    have hz0 : ∀ j, 0 ≤ z j := by
      refine Fin.lastCases (hzl ▸ mul_nonneg (Nat.cast_nonneg _) hμ0) fun i => ?_
      rw [hzi]
      split_ifs with hi
      · exact sub_nonneg.2 (hμle i hi)
      · rw [sub_zero]
        exact hyt.1.1 i
    have hsum : ∑ j, z j = 1 := by
      rw [← sum_stellarMap hne z, hz, AbstractSimplicialComplex.stellarMap_stellarInv, hyt.1.2]
    set S := univ.filter fun j => z j ≠ 0 with hS
    have hSne : S.Nonempty := by
      obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
      exact ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
    have hold : oldPart S ⊆ t := fun i hi => by
      by_contra hit
      have h := (mem_filter.1 (mem_oldPart.1 hi)).2
      rw [hzi, hyt.2 i hit] at h
      split_ifs at h with hif
      · exact h (by linarith [hμle i hif, hyt.2 i hit])
      · exact h (sub_zero 0)
    obtain ⟨i₀, hi₀, him⟩ := exists_mem_eq_inf' hne y
    refine Set.mem_iUnion₂.2 ⟨S, mem_starComplex.2 ⟨hSne, fun h => ?_, ?_⟩, ⟨hz0, hsum⟩,
      fun j hj => by_contra fun h => hj (mem_filter.2 ⟨mem_univ j, h⟩)⟩
    · refine (mem_filter.1 (mem_oldPart.1 (h hi₀))).2 ?_
      rw [hzi, if_pos hi₀, sub_eq_zero]
      exact him.symm
    split_ifs with hl
    · refine Canon.Stellar.isLowerSet_baseFaces K ?_ (Or.inr ht)
      refine union_subset (fun i hi => by_contra fun hit => (mem_filter.1 hl).2 ?_) hold
      rw [hzl, le_antisymm (hyt.2 i hit ▸ hμle i hi) hμ0, mul_zero]
    · exact Canon.Stellar.isLowerSet_baseFaces K hold (Or.inr ht)
  { toFun := fun x => ⟨stellarMap f x, (hto x x.2).1⟩
    invFun := fun y => ⟨stellarInv f hne y, hinv y y.2⟩
    left_inv := fun x => Subtype.ext
      (AbstractSimplicialComplex.stellarInv_stellarMap f hne _ (hto x x.2).2)
    right_inv := fun y => Subtype.ext (AbstractSimplicialComplex.stellarMap_stellarInv f hne _)
    continuous_toFun := ((AbstractSimplicialComplex.continuous_stellarMap f).comp
      continuous_subtype_val).subtype_mk _
    continuous_invFun := ((AbstractSimplicialComplex.continuous_stellarInv f hne).comp
      continuous_subtype_val).subtype_mk _ }

/-- Where the centre has no weight the homeomorphism keeps the coordinates. -/
theorem starHomeomorph_apply_castSucc {n : ℕ} {ι : Fin n → Fin N} (hι : Function.Injective ι)
    {y : Fin n → ℝ} (hy : ∑ v, y v = 1) (y' : (starComplex K f hf h2).stdRealization)
    (h : ∀ v, y'.1 ((ι v).castSucc) = y v) (v : Fin n) :
    (starHomeomorph K f hf h2 y').1 (ι v) = y v := by
  classical
  let z : Fin (N + 1) → ℝ := y'.1
  obtain ⟨S, -, hyS⟩ := Set.mem_iUnion₂.1 y'.2
  have hlast : z (Fin.last _) = 0 := by
    have h1 : ∑ j ∈ univ.image (fun v => (ι v).castSucc), z j = 1 := by
      rw [sum_image (fun a _ b _ e => hι (Fin.castSucc_injective _ e)), ← hy]
      exact sum_congr rfl fun v _ => h v
    have h2' : ∑ j ∈ insert (Fin.last _) (univ.image fun v => (ι v).castSucc), z j ≤ ∑ j, z j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hyS.1.1 j
    rw [sum_insert (by simp [Fin.castSucc_ne_last]), h1,
      show ∑ j, z j = 1 from hyS.1.2] at h2'
    exact le_antisymm (by linarith) (hyS.1.1 _)
  show stellarMap f z (ι v) = y v
  simp only [stellarMap, hlast, zero_div, ite_self, add_zero]
  exact h v

variable {X : Type*} [TopologicalSpace X]

/-- The triangulation starred at the simplex `f`. -/
def starTriangulation (T : TriangulationB X) (f : Finset (Fin T.numVertices))
    (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) : TriangulationB X :=
  .ofHomeomorph (starComplex T.complex f hf h2)
    ((starHomeomorph T.complex f hf h2).trans T.toHomeomorph)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I 1 X]

/-- Starring keeps the class `C¹`. -/
theorem isOfClass_starTriangulation {T : TriangulationB X} (hT : T.IsOfClass I 1)
    {f : Finset (Fin T.numVertices)} (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) :
    (starTriangulation T f hf h2).IsOfClass I 1 := by
  classical
  have hne : f.Nonempty := card_pos.1 (by omega)
  refine ⟨le_rfl, fun (S : Finset (Fin (T.numVertices + 1))) hS => ?_⟩
  have hS' : S ∈ (starComplex T.complex f hf h2).faces := hS
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 _ (carrierFace_mem hS')
  let ℓ : (Fin (T.numVertices + 1) → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc +
      (if i ∈ f then (f.card : ℝ)⁻¹ else 0) • ContinuousLinearMap.proj (Fin.last _)
  have hℓ : ∀ x, ℓ x = stellarMap f x := fun x => funext fun i => by
    simp only [ℓ, ContinuousLinearMap.pi_apply, add_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, stellarMap]
    split_ifs <;> ring
  have hmaps : Set.MapsTo ℓ (closedFace S) (closedFace (carrierFace f S)) := fun x hx => by
    rw [hℓ]
    exact stellarMap_mem_closedFace hne hx
  refine ⟨g ∘ ℓ, fun y hy => ?_, hgc.comp ℓ.contMDiff.contMDiffOn hmaps, ?_⟩
  · show g (ℓ y.1) = _
    refine (congrArg g (hℓ _)).trans ?_
    exact hg (starHomeomorph T.complex f hf h2 y) (stellarMap_mem_closedFace hne hy)
  intro (y : Fin (T.numVertices + 1) → ℝ) hy (L : (Fin (T.numVertices + 1) → ℝ) →L[ℝ] E)
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin (T.numVertices + 1) → ℝ) I (g ∘ ℓ) (closedFace S) y L)
    (v : Fin (T.numVertices + 1) → ℝ) hv hsum hLv
  have hg₂ := ((hgc (ℓ y) (hmaps hy)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hcomp := hg₂.comp y ℓ.hasFDerivWithinAt.hasMFDerivWithinAt hmaps
  have h0 : ℓ v = 0 := by
    refine hinj (ℓ y) (hmaps hy) _ hg₂ _ (fun i hi => ?_) ?_ ?_
    · rw [hℓ]
      exact stellarMap_eq_zero hv hi
    · rw [hℓ]
      exact (sum_stellarMap hne v).trans hsum
    · exact (TriangulationB.mfderivWithin_eq_on_directions hy hv hsum hcomp hL).trans hLv
  rw [hℓ] at h0
  obtain ⟨i₀, hi₀, hi₀'⟩ := not_subset.1 (mem_starComplex.1 hS').2.1
  have hlast : v (Fin.last _) = 0 := by
    have h := congrFun h0 i₀
    simp only [stellarMap, if_pos hi₀, Pi.zero_apply] at h
    rw [hv _ fun hm => hi₀' (mem_oldPart.2 hm), zero_add, div_eq_zero_iff] at h
    exact h.resolve_right (Nat.cast_ne_zero.2 hne.card_pos.ne')
  refine funext (Fin.lastCases hlast fun i => ?_)
  have h := congrFun h0 i
  simp only [stellarMap, hlast, zero_div, ite_self, add_zero, Pi.zero_apply] at h
  exact h

end DefectTQFT

end
