/-
Integer functions on the components of a space glued along a seam.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Componentwise
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Sets.Closeds

/-!
# Components of a space glued along a seam

Let `X` be covered by closed copies of `A` and of `B` meeting along a copy of `F`.  The integer
functions on the components of `A` and of `B` map onto those of `X`, and the kernel consists of
the differences on the components of `F`.  In terms of additive functions of open and closed
parts: two of them which sum to zero on `X` are opposite images of one on the seam.

## Main definitions

* `BordismPresentation.Signature.componentSum`: the value on a part of a function of components.

## Main results

* `BordismPresentation.Signature.exists_mapDomain_add_eq`,
  `BordismPresentation.Signature.exists_seam_of_mapDomain_add_eq_zero`: for components.
* `BordismPresentation.Signature.exists_seam_additive`: for additive functions of parts.
-/

open Set Function Topology TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

variable {A B X F : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace F]

/-- The image of a function of the components under a continuous map. -/
abbrev pushComponents {k : A → X} (hk : Continuous k) (s : ConnectedComponents A →₀ ℤ) :
    ConnectedComponents X →₀ ℤ :=
  s.mapDomain hk.connectedComponentsMap

/-- Functions of the components of a covered space come from the pieces. -/
theorem exists_mapDomain_add_eq {k₁ : A → X} (hk₁ : Continuous k₁) {k₂ : B → X}
    (hk₂ : Continuous k₂) (hcover : range k₁ ∪ range k₂ = univ)
    (r : ConnectedComponents X →₀ ℤ) :
    ∃ s t, pushComponents hk₁ s + pushComponents hk₂ t = r := by
  induction r using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp [pushComponents]⟩
  | add r r' hr hr' =>
    obtain ⟨s, t, rfl⟩ := hr
    obtain ⟨s', t', rfl⟩ := hr'
    exact ⟨s + s', t + t', by simp only [pushComponents, Finsupp.mapDomain_add]; abel⟩
  | single c n =>
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases (hcover.symm ▸ mem_univ x : x ∈ range k₁ ∪ range k₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Finsupp.single (a : ConnectedComponents A) n, 0, by
        simp [pushComponents, Continuous.connectedComponentsMap,
          Continuous.connectedComponentsLift_apply_coe]⟩
    · exact ⟨0, Finsupp.single (b : ConnectedComponents B) n, by
        simp [pushComponents, Continuous.connectedComponentsMap,
          Continuous.connectedComponentsLift_apply_coe]⟩

variable [LocallyConnectedSpace A] [LocallyConnectedSpace B]

/-- Functions of the components of two pieces with the same image agree up to the seam. -/
theorem exists_seam_of_mapDomain_add_eq_zero {k₁ : A → X} (hk₁ : IsClosedEmbedding k₁)
    {k₂ : B → X} (hk₂ : IsClosedEmbedding k₂) (hcover : range k₁ ∪ range k₂ = univ)
    {jA : F → A} (hjA : Continuous jA) {jB : F → B} (hjB : Continuous jB)
    (hglue : ∀ a b, k₁ a = k₂ b → ∃ y, a = jA y ∧ b = jB y)
    {s : ConnectedComponents A →₀ ℤ} {t : ConnectedComponents B →₀ ℤ}
    (h : pushComponents hk₁.continuous s + pushComponents hk₂.continuous t = 0) :
    ∃ u, pushComponents hjA u = s ∧ -pushComponents hjB u = t := by
  classical
  let δ : (ConnectedComponents F →₀ ℤ) →+
      (ConnectedComponents A →₀ ℤ) × (ConnectedComponents B →₀ ℤ) :=
    AddMonoidHom.prod (Finsupp.mapDomain.addMonoidHom (M := ℤ) hjA.connectedComponentsMap)
      (-Finsupp.mapDomain.addMonoidHom (M := ℤ) hjB.connectedComponentsMap)
  let Q := ((ConnectedComponents A →₀ ℤ) × (ConnectedComponents B →₀ ℤ)) ⧸ δ.range
  let π := QuotientAddGroup.mk' δ.range
  let ιA : A → Q := fun a => π (Finsupp.single (a : ConnectedComponents A) 1, 0)
  let ιB : B → Q := fun b => π (0, Finsupp.single (b : ConnectedComponents B) 1)
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have hA : Continuous ιA := (continuous_of_discreteTopology (f := fun c =>
    π (Finsupp.single c 1, 0))).comp ConnectedComponents.continuous_coe
  have hB : Continuous ιB := (continuous_of_discreteTopology (f := fun c =>
    π (0, Finsupp.single c 1))).comp ConnectedComponents.continuous_coe
  obtain ⟨q, hq, hqA, hqB⟩ := exists_continuous_of_cover hk₁ hk₂ hcover hA hB fun a b hab => by
    obtain ⟨y, rfl, rfl⟩ := hglue a b hab
    refine (QuotientAddGroup.eq).2 ⟨-Finsupp.single (y : ConnectedComponents F) 1, ?_⟩
    simp [δ, Continuous.connectedComponentsMap, ← Finsupp.single_neg]
  let Φ : (ConnectedComponents X →₀ ℤ) →+ Q :=
    Finsupp.liftAddHom fun c => zmultiplesHom Q (hq.connectedComponentsLift c)
  have hΦA : Φ.comp (Finsupp.mapDomain.addMonoidHom hk₁.continuous.connectedComponentsMap) =
      π.comp (AddMonoidHom.inl _ _) := by
    refine Finsupp.addHom_ext fun c n => ?_
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    simp [Φ, ιA, hqA, Continuous.connectedComponentsMap,
      Continuous.connectedComponentsLift_apply_coe, ← map_zsmul]
  have hΦB : Φ.comp (Finsupp.mapDomain.addMonoidHom hk₂.continuous.connectedComponentsMap) =
      π.comp (AddMonoidHom.inr _ _) := by
    refine Finsupp.addHom_ext fun c n => ?_
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
    simp [Φ, ιB, hqB, Continuous.connectedComponentsMap,
      Continuous.connectedComponentsLift_apply_coe, ← map_zsmul]
  have h0 : π (s, t) = 0 := by
    have hs := DFunLike.congr_fun hΦA s
    have ht := DFunLike.congr_fun hΦB t
    have e := congrArg Φ h
    rw [map_add, map_zero] at e
    calc π (s, t) = π (s, 0) + π (0, t) := by rw [← map_add]; simp
      _ = 0 := by
        rw [show π (s, 0) = _ from hs.symm, show π (0, t) = _ from ht.symm]
        exact e
  obtain ⟨u, hu⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu⟩

omit [LocallyConnectedSpace A] [LocallyConnectedSpace B]

/-- The value on a part of a function of components: the sum over the components in it. -/
def componentSum (s : ConnectedComponents A →₀ ℤ) (D : Set A) : ℤ :=
  open scoped Classical in
  s.sum fun c n => if c ∈ ConnectedComponents.mk '' D then n else 0

/-- An open and closed part contains the components of its points. -/
theorem mk_mem_image_iff {D : Set A} (hD : IsClopen D) (a : A) :
    (a : ConnectedComponents A) ∈ ConnectedComponents.mk '' D ↔ a ∈ D := by
  refine ⟨fun ⟨b, hb, hba⟩ => ?_, fun h => mem_image_of_mem _ h⟩
  exact hD.connectedComponent_subset hb
    ((ConnectedComponents.coe_eq_coe.1 hba).symm ▸ mem_connectedComponent)

/-- The value is additive in the function. -/
theorem componentSum_add (s t : ConnectedComponents A →₀ ℤ) (D : Set A) :
    componentSum (s + t) D = componentSum s D + componentSum t D := by
  classical
  exact Finsupp.sum_add_index' (fun c => ite_self 0) fun c m n => by split <;> simp

/-- The value of the opposite function. -/
theorem componentSum_neg (s : ConnectedComponents A →₀ ℤ) (D : Set A) :
    componentSum (-s) D = -componentSum s D := by
  have h := componentSum_add (-s) s D
  rw [neg_add_cancel] at h
  simp only [componentSum, Finsupp.sum_zero_index] at h ⊢
  omega

/-- The image of a function has on a part the value of the function on the preimage. -/
theorem componentSum_pushComponents {k : A → X} (hk : Continuous k) {D : Set X} (hD : IsClopen D)
    (s : ConnectedComponents A →₀ ℤ) :
    componentSum (pushComponents hk s) D = componentSum s (k ⁻¹' D) := by
  classical
  rw [componentSum, componentSum, pushComponents]
  refine (Finsupp.sum_mapDomain_index
    (h := fun c n => if c ∈ ConnectedComponents.mk '' D then n else 0) (fun c => ?_)
    fun c m n => ?_).trans (Finsupp.sum_congr fun c _ => ?_)
  · simp
  · split <;> simp
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  simp [Continuous.connectedComponentsMap, Continuous.connectedComponentsLift_apply_coe,
    mk_mem_image_iff hD, mk_mem_image_iff (hD.preimage hk)]

/-- A function of components is determined by its values on the parts. -/
theorem componentSum_injective [LocallyConnectedSpace A] {s t : ConnectedComponents A →₀ ℤ}
    (h : ∀ D : Clopens A, componentSum s (D : Set A) = componentSum t (D : Set A)) : s = t := by
  classical
  ext c
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  have key : ∀ u : ConnectedComponents A →₀ ℤ,
      componentSum u (connectedComponent a) = u (a : ConnectedComponents A) := fun u => by
    have hm : ConnectedComponents.mk '' connectedComponent a = {(a : ConnectedComponents A)} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_image_of_mem _ mem_connectedComponent, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      exact ConnectedComponents.coe_eq_coe'.2 hb
    simp +contextual [componentSum, hm, Finsupp.sum_ite_eq']
  simpa [key] using h ⟨connectedComponent a, isClopen_connectedComponent⟩

/-- An additive function of open and closed parts is a function of the components. -/
theorem exists_componentSum_eq [CompactSpace A] [LocallyConnectedSpace A] (w : Clopens A → ℤ)
    (hw : ∀ D D' : Clopens A, Disjoint (D : Set A) D' → w (D ⊔ D') = w D + w D') :
    ∃ s, ∀ D : Clopens A, componentSum s (D : Set A) = w D := by
  classical
  have : CompactSpace (ConnectedComponents A) := Quotient.compactSpace
  have : Finite (ConnectedComponents A) := finite_of_compact_of_discrete
  have : Fintype (ConnectedComponents A) := Fintype.ofFinite _
  let part : Set (ConnectedComponents A) → Clopens A := fun S =>
    ⟨ConnectedComponents.mk ⁻¹' S,
      (isClopen_discrete S).preimage ConnectedComponents.continuous_coe⟩
  let s : ConnectedComponents A →₀ ℤ := Finsupp.equivFunOnFinite.symm fun c => w (part {c})
  refine ⟨s, fun D => ?_⟩
  have h0 : w (part ∅) = 0 := by
    have h := hw (part ∅) (part ∅) (by simp [part])
    rw [sup_idem] at h
    omega
  have key : ∀ S : Finset (ConnectedComponents A), w (part S) = ∑ c ∈ S, w (part {c}) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert c S hc hS =>
      rw [Finset.sum_insert hc, ← hS, ← hw _ _ ?_]
      · exact congrArg w (Clopens.ext (by ext; simp [part]))
      · exact disjoint_left.2 fun a ha ha' => hc (by
          have : (a : ConnectedComponents A) = c := ha
          exact this ▸ Finset.mem_coe.1 ha')
  have hD : part (ConnectedComponents.mk '' (D : Set A)) = D := by
    ext a
    exact mk_mem_image_iff D.isClopen a
  conv_rhs => rw [← hD, ← Set.coe_toFinset (ConnectedComponents.mk '' (D : Set A))]
  rw [key, componentSum,
    Finsupp.sum_fintype s (fun c n => if c ∈ ConnectedComponents.mk '' (D : Set A) then n else 0)
      (fun c => ite_self 0), ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun c _ => rfl

/-- **The seam carries all ambiguity of a splitting**: additive functions on the two pieces
whose sum vanishes on every part of the glued space are opposite images of one function of the
components of the seam. -/
theorem exists_seam_additive [CompactSpace A] [LocallyConnectedSpace A] [CompactSpace B]
    [LocallyConnectedSpace B] [LocallyConnectedSpace X] {k₁ : A → X} (hk₁ : IsClosedEmbedding k₁)
    {k₂ : B → X} (hk₂ : IsClosedEmbedding k₂) (hcover : range k₁ ∪ range k₂ = univ)
    {jA : F → A} (hjA : Continuous jA) {jB : F → B} (hjB : Continuous jB)
    (hglue : ∀ a b, k₁ a = k₂ b → ∃ y, a = jA y ∧ b = jB y) (wA : Clopens A → ℤ)
    (hwA : ∀ D D' : Clopens A, Disjoint (D : Set A) D' → wA (D ⊔ D') = wA D + wA D')
    (wB : Clopens B → ℤ)
    (hwB : ∀ D D' : Clopens B, Disjoint (D : Set B) D' → wB (D ⊔ D') = wB D + wB D')
    (h : ∀ D : Clopens X, wA ⟨k₁ ⁻¹' D, D.isClopen.preimage hk₁.continuous⟩ +
      wB ⟨k₂ ⁻¹' D, D.isClopen.preimage hk₂.continuous⟩ = 0) :
    ∃ u : ConnectedComponents F →₀ ℤ,
      (∀ D : Clopens A, wA D = componentSum u (jA ⁻¹' D)) ∧
        ∀ E : Clopens B, wB E = -componentSum u (jB ⁻¹' E) := by
  obtain ⟨s, hs⟩ := exists_componentSum_eq wA hwA
  obtain ⟨t, ht⟩ := exists_componentSum_eq wB hwB
  have h0 : pushComponents hk₁.continuous s + pushComponents hk₂.continuous t = 0 := by
    refine componentSum_injective fun D => ?_
    rw [componentSum_add, componentSum_pushComponents hk₁.continuous D.isClopen,
      componentSum_pushComponents hk₂.continuous D.isClopen,
      show componentSum (0 : ConnectedComponents X →₀ ℤ) (D : Set X) = 0 from
        Finsupp.sum_zero_index]
    have := hs ⟨k₁ ⁻¹' D, D.isClopen.preimage hk₁.continuous⟩
    have := ht ⟨k₂ ⁻¹' D, D.isClopen.preimage hk₂.continuous⟩
    have := h D
    simp_all
  obtain ⟨u, rfl, rfl⟩ := exists_seam_of_mapDomain_add_eq_zero hk₁ hk₂ hcover hjA hjB hglue h0
  refine ⟨u, fun D => ?_, fun E => ?_⟩
  · rw [← hs, componentSum_pushComponents hjA D.isClopen]
  · rw [← ht, componentSum_neg, componentSum_pushComponents hjB E.isClopen]

end BordismPresentation.Signature
