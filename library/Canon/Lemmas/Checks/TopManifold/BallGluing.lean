import Canon.Lemmas.Manifold.OpenGluing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Two spaces glued along the boundary spheres of removed balls

Let `i₁ : E → M` and `i₂ : E → N` be open embeddings of a Euclidean space `E`. This file glues `M`
minus the open ball `i₁ (B)` to `N` minus the open ball `i₂ (B)` along the spheres `i₁ (S)` and
`i₂ (S)`, and compares the result with spaces that are covered by open copies of `M` minus a point
and `N` minus a point, matched by the inversion in the unit sphere.

## Main definitions and results

* `Checks.BallGluing.Glued i₁ i₂`: the glued space.
* `Checks.BallGluing.IsMatched i₁ i₂ j₁ j₂`: the maps `j₁` and `j₂` cover a space by open copies of
  `M ∖ i₁ 0` and `N ∖ i₂ 0` matched by the inversion.
* `Checks.BallGluing.IsMatched.exists_homeomorph`: such a space is the glued one.
* `Checks.BallGluing.exists_isMatched`: the glued space has such a cover.
-/

open Set Topology Metric EuclideanGeometry

namespace Checks.BallGluing

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type u} {N : Type v}
  {P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The points `i₁ u` and `i₂ u` of the two boundary spheres are identified. -/
inductive Rel (i₁ : E → M) (i₂ : E → N) :
    ↥(i₁ '' ball 0 1)ᶜ ⊕ ↥(i₂ '' ball 0 1)ᶜ → ↥(i₁ '' ball 0 1)ᶜ ⊕ ↥(i₂ '' ball 0 1)ᶜ → Prop
  | sphere (u : E) (hu : u ∈ sphere (0 : E) 1)
      (h₁ : i₁ u ∈ (i₁ '' ball 0 1)ᶜ) (h₂ : i₂ u ∈ (i₂ '' ball 0 1)ᶜ) :
      Rel i₁ i₂ (.inl ⟨i₁ u, h₁⟩) (.inr ⟨i₂ u, h₂⟩)

/-- The space `M` minus the open unit ball of `i₁`, glued to `N` minus the open unit ball of `i₂`
along the unit spheres. -/
def Glued (i₁ : E → M) (i₂ : E → N) : Type _ :=
  Quot (Rel i₁ i₂)

instance (i₁ : E → M) (i₂ : E → N) :
    TopologicalSpace (Glued i₁ i₂) :=
  inferInstanceAs (TopologicalSpace (Quot (Rel i₁ i₂)))

variable {i₁ : E → M} {i₂ : E → N}
  {j₁ : M → P} {j₂ : N → P}

/-- The inversion in the unit sphere. -/
noncomputable abbrev inv (x : E) : E :=
  inversion 0 1 x

/-- The inversion is an involution. -/
theorem inv_inv (x : E) : inv (inv x) = x :=
  inversion_inversion _ one_ne_zero x

/-- The inverse of a point other than the centre is not the centre. -/
theorem inv_ne_zero {x : E} (hx : x ≠ 0) : inv x ≠ 0 :=
  fun h => hx ((inversion_eq_center one_ne_zero).1 h)

/-- The inversion fixes the unit sphere. -/
theorem inv_of_mem_sphere {u : E}
    (hu : u ∈ sphere (0 : E) 1) : inv u = u :=
  inversion_of_mem_sphere hu

/-- The norm of the inverse point. -/
theorem norm_inv (x : E) : ‖inv x‖ = ‖x‖⁻¹ := by
  have := dist_inversion_center (0 : E) x 1
  simpa [dist_zero_right] using this

/-- The maps `j₁` and `j₂` cover a space by open copies of `M` minus `i₁ 0` and of `N` minus
`i₂ 0`, which meet in the punctured chart and are matched there by the inversion. -/
structure IsMatched (i₁ : E → M) (i₂ : E → N)
    (j₁ : M → P) (j₂ : N → P) : Prop where
  /-- The first chart. -/
  left : IsOpenEmbedding i₁
  /-- The second chart. -/
  right : IsOpenEmbedding i₂
  /-- The copy of the first space. -/
  fst : IsOpenEmbedding (({i₁ 0}ᶜ : Set M).domRestrict j₁)
  /-- The copy of the second space. -/
  snd : IsOpenEmbedding (({i₂ 0}ᶜ : Set N).domRestrict j₂)
  /-- The copies cover. -/
  union_eq : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ
  /-- The copies meet in the punctured chart. -/
  inter_eq : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ)
  /-- The matching. -/
  match_eq : ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (inv x))

namespace IsMatched

/-- The two spaces may be exchanged. -/
theorem symm (h : IsMatched i₁ i₂ j₁ j₂) : IsMatched i₂ i₁ j₂ j₁ where
  left := h.right
  right := h.left
  fst := h.snd
  snd := h.fst
  union_eq := by rw [union_comm, h.union_eq]
  inter_eq := by
    rw [inter_comm, h.inter_eq]
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, inv_ne_zero hx, rfl⟩, (h.match_eq x hx).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, inv_ne_zero hy, rfl⟩, by rw [h.match_eq _ (inv_ne_zero hy), inv_inv]⟩
  match_eq x hx := by rw [h.match_eq _ (inv_ne_zero hx), inv_inv]

/-- The first copy is embedded. -/
theorem injOn (h : IsMatched i₁ i₂ j₁ j₂) : InjOn j₁ {i₁ 0}ᶜ :=
  injOn_iff_injective.2 h.fst.injective

omit [InnerProductSpace ℝ E] [TopologicalSpace M] in
/-- A point outside the open ball is not its centre. -/
theorem ne_centre {m : M} (hm : m ∈ (i₁ '' ball (0 : E) 1)ᶜ) :
    m ∈ ({i₁ 0}ᶜ : Set M) :=
  fun h => hm ⟨0, mem_ball_self one_pos, h.symm⟩

/-- What the copy of `M` minus the open ball misses is the copy of `N` minus the closed ball. -/
theorem compl_image (h : IsMatched i₁ i₂ j₁ j₂) :
    (j₁ '' (i₁ '' ball 0 1)ᶜ)ᶜ = j₂ '' (i₂ '' closedBall 0 1)ᶜ := by
  ext p
  constructor
  · intro hp
    have key : ∀ x, x ≠ 0 → ‖x‖ < 1 → j₁ (i₁ x) ∈ j₂ '' (i₂ '' closedBall 0 1)ᶜ := by
      intro x hx hx1
      refine ⟨i₂ (inv x), ?_, (h.match_eq x hx).symm⟩
      rintro ⟨y, hy, hyx⟩
      rw [h.right.injective hyx, mem_closedBall_zero_iff, norm_inv] at hy
      exact absurd ((one_lt_inv₀ (norm_pos_iff.2 hx)).2 hx1) (not_lt.2 hy)
    rcases (h.union_eq.symm ▸ mem_univ p : p ∈ j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ) with
      ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · by_cases hmb : m ∈ i₁ '' ball 0 1
      · obtain ⟨x, hx, rfl⟩ := hmb
        exact key x (fun h0 => hm (by rw [h0]; rfl)) (mem_ball_zero_iff.1 hx)
      · exact (hp ⟨m, hmb, rfl⟩).elim
    · by_cases hmb : m ∈ i₂ '' closedBall 0 1
      · obtain ⟨y, hy, rfl⟩ := hmb
        have hy0 : y ≠ 0 := fun h0 => hm (by rw [h0]; rfl)
        refine (hp ⟨i₁ (inv y), ?_, (h.symm.match_eq y hy0).symm⟩).elim
        rintro ⟨z, hz, hzy⟩
        rw [h.left.injective hzy, mem_ball_zero_iff, norm_inv] at hz
        exact absurd (mem_closedBall_zero_iff.1 hy)
          (not_le.2 ((inv_lt_one₀ (norm_pos_iff.2 hy0)).1 hz))
      · exact ⟨m, hmb, rfl⟩
  · rintro ⟨m, hm, rfl⟩ ⟨a, ha, hap⟩
    have hm0 : m ∈ ({i₂ 0}ᶜ : Set N) := fun h0 => hm ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
    have hp : j₂ m ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ := ⟨⟨a, ne_centre ha, hap⟩, m, hm0, rfl⟩
    rw [h.inter_eq] at hp
    obtain ⟨_, ⟨x, hx, rfl⟩, hxm⟩ := hp
    have hxa : i₁ x = a :=
      h.injOn (fun h0 => hx (h.left.injective h0)) (ne_centre ha) (hxm.trans hap.symm)
    have hmx : m = i₂ (inv x) := h.symm.injOn hm0
      (fun h0 => inv_ne_zero hx (h.right.injective h0)) (by rw [← h.match_eq x hx, hxm])
    refine hm ⟨inv x, ?_, hmx.symm⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    refine inv_le_one_of_one_le₀ (not_lt.1 fun h1 => ha ⟨x, mem_ball_zero_iff.2 h1, hxa⟩)

/-- The copy of `M` minus the open ball is a closed subspace. -/
theorem isClosedEmbedding [ProperSpace E] [T2Space N] (h : IsMatched i₁ i₂ j₁ j₂) :
    IsClosedEmbedding (((i₁ '' ball 0 1)ᶜ : Set M).domRestrict j₁) := by
  refine ⟨?_, ?_⟩
  · exact h.fst.isEmbedding.comp (IsEmbedding.inclusion fun m hm => ne_centre hm)
  · rw [range_domRestrict, ← isOpen_compl_iff, h.compl_image]
    have hc : IsOpen (i₂ '' closedBall 0 1)ᶜ :=
      ((isCompact_closedBall _ _).image h.right.continuous).isClosed.isOpen_compl
    have := h.snd.isOpenMap _ (hc.preimage continuous_subtype_val)
    convert this using 1
    ext p
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, fun h0 => hm ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩⟩, hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m, hm, rfl⟩

/-- The copies of the two complements of balls meet in the unit sphere only. -/
theorem exists_sphere (h : IsMatched i₁ i₂ j₁ j₂) {a : M} (ha : a ∈ (i₁ '' ball 0 1)ᶜ) {b : N}
    (hb : b ∈ (i₂ '' ball 0 1)ᶜ) (hab : j₁ a = j₂ b) :
    ∃ u ∈ sphere (0 : E) 1, i₁ u = a ∧ i₂ u = b := by
  have hp : j₂ b ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ := ⟨⟨a, ne_centre ha, hab⟩, b, ne_centre hb, rfl⟩
  rw [h.inter_eq] at hp
  obtain ⟨_, ⟨x, hx, rfl⟩, hxb⟩ := hp
  have hxa : i₁ x = a :=
    h.injOn (fun h0 => hx (h.left.injective h0)) (ne_centre ha) (hxb.trans hab.symm)
  have hxb' : i₂ (inv x) = b := h.symm.injOn (fun h0 => inv_ne_zero hx (h.right.injective h0))
    (ne_centre hb) (by rw [← h.match_eq x hx, hxb])
  have h1 : 1 ≤ ‖x‖ := not_lt.1 fun h1 => ha ⟨x, mem_ball_zero_iff.2 h1, hxa⟩
  have h2 : 1 ≤ ‖x‖⁻¹ := not_lt.1 fun h2 =>
    hb ⟨inv x, mem_ball_zero_iff.2 (by rwa [norm_inv]), hxb'⟩
  have hs : x ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.2 (le_antisymm ((one_le_inv₀ (norm_pos_iff.2 hx)).1 h2) h1)
  exact ⟨x, hs, hxa, by rw [← hxb', inv_of_mem_sphere hs]⟩

/-- A space covered by matched copies is the glued space, with the copies as its two pieces. -/
theorem exists_homeomorph [ProperSpace E] [T2Space M] [T2Space N] (h : IsMatched i₁ i₂ j₁ j₂) :
    ∃ e : Glued i₁ i₂ ≃ₜ P, (∀ a, e (Quot.mk _ (.inl a)) = j₁ a) ∧
      ∀ b, e (Quot.mk _ (.inr b)) = j₂ b := by
  let π : ↥(i₁ '' ball 0 1)ᶜ ⊕ ↥(i₂ '' ball 0 1)ᶜ → P :=
    Sum.elim ((i₁ '' ball 0 1)ᶜ.domRestrict j₁) ((i₂ '' ball 0 1)ᶜ.domRestrict j₂)
  have hc : IsClosedMap π :=
    h.isClosedEmbedding.isClosedMap.sumElim h.symm.isClosedEmbedding.isClosedMap
  have hπ : Continuous π :=
    h.isClosedEmbedding.continuous.sumElim h.symm.isClosedEmbedding.continuous
  have hs : Function.Surjective π := by
    intro p
    by_cases hp : p ∈ j₁ '' (i₁ '' ball 0 1)ᶜ
    · obtain ⟨a, ha, rfl⟩ := hp
      exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · have hp' : p ∈ (j₁ '' (i₁ '' ball 0 1)ᶜ)ᶜ := hp
      rw [h.compl_image] at hp'
      obtain ⟨b, hb, rfl⟩ := hp'
      exact ⟨.inr ⟨b, fun h0 => hb (image_mono ball_subset_closedBall h0)⟩, rfl⟩
  have hr : ∀ x y, Rel i₁ i₂ x y → π x = π y := by
    rintro _ _ ⟨u, hu, h₁, h₂⟩
    change j₁ (i₁ u) = j₂ (i₂ u)
    rw [h.match_eq u (ne_of_mem_sphere hu one_ne_zero), inv_of_mem_sphere hu]
  let f : Glued i₁ i₂ → P := Quot.lift π hr
  have hf : IsQuotientMap f :=
    IsQuotientMap.of_comp continuous_quot_mk (continuous_quot_lift hr hπ)
      (hc.isQuotientMap hπ hs)
  have hfi : Function.Injective f := by
    rintro ⟨⟨a, ha⟩ | ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩ | ⟨b', hb'⟩⟩ hab
    · exact congrArg (fun z => Quot.mk (Rel i₁ i₂) (Sum.inl z))
        (h.isClosedEmbedding.injective hab)
    · obtain ⟨u, hu, rfl, rfl⟩ := h.exists_sphere ha hb' hab
      exact Quot.sound (Rel.sphere u hu ha hb')
    · obtain ⟨u, hu, rfl, rfl⟩ := h.exists_sphere ha' hb hab.symm
      exact (Quot.sound (Rel.sphere u hu ha' hb)).symm
    · exact congrArg (fun z => Quot.mk (Rel i₁ i₂) (Sum.inr z))
        (h.symm.isClosedEmbedding.injective hab)
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hf, hfi⟩).homeomorph f, fun _ => rfl,
    fun _ => rfl⟩

/-- A homeomorphism carries matched copies to matched copies. -/
theorem comp {Q : Type*} [TopologicalSpace Q] (h : IsMatched i₁ i₂ j₁ j₂) (f : P ≃ₜ Q) :
    IsMatched i₁ i₂ (f ∘ j₁) (f ∘ j₂) where
  left := h.left
  right := h.right
  fst := f.isOpenEmbedding.comp h.fst
  snd := f.isOpenEmbedding.comp h.snd
  union_eq := by
    rw [image_comp, image_comp, ← image_union, h.union_eq, image_univ]
    exact f.surjective.range_eq
  inter_eq := by rw [image_comp, image_comp, ← image_inter f.injective, h.inter_eq, image_comp]
  match_eq x hx := congrArg f (h.match_eq x hx)

end IsMatched

section Existence

/-- The chart without its centre. -/
def puncturedChart (h₁ : IsOpenEmbedding i₁)
    (x : ({0}ᶜ : Set E)) : ({i₁ 0}ᶜ : Set M) :=
  ⟨i₁ x, fun h => x.2 (h₁.injective h)⟩

omit [InnerProductSpace ℝ E] in
/-- The chart without its centre is an open embedding. -/
theorem isOpenEmbedding_puncturedChart [T1Space M] (h₁ : IsOpenEmbedding i₁) :
    IsOpenEmbedding (puncturedChart h₁) :=
  IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    (h₁.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal)

/-- The inversion of the punctured space. -/
noncomputable def puncturedInv (x : ({0}ᶜ : Set E)) :
    ({0}ᶜ : Set E) :=
  ⟨inv x, inv_ne_zero x.2⟩

/-- The inversion of the punctured space is continuous. -/
theorem continuous_puncturedInv : Continuous (puncturedInv (E := E)) :=
  (Continuous.inversion continuous_const continuous_const continuous_subtype_val
    fun x => x.2).subtype_mk _

variable [Nontrivial E]

instance : Nonempty ({0}ᶜ : Set E) :=
  nonempty_subtype.2 (exists_ne 0)

/-- The matching of the two punctured charts by the inversion, with arbitrary values elsewhere. -/
noncomputable def matching (h₁ : IsOpenEmbedding i₁) (h₂ : IsOpenEmbedding i₂) :
    ({i₁ 0}ᶜ : Set M) → ({i₂ 0}ᶜ : Set N) :=
  Function.extend (puncturedChart h₁) (puncturedChart h₂ ∘ puncturedInv)
    fun _ => puncturedChart h₂ (Classical.arbitrary _)

/-- The matching on the punctured chart is the inversion. -/
theorem matching_puncturedChart (h₁ : IsOpenEmbedding i₁) (h₂ : IsOpenEmbedding i₂)
    (x : ({0}ᶜ : Set E)) :
    matching h₁ h₂ (puncturedChart h₁ x) = puncturedChart h₂ (puncturedInv x) :=
  Function.Injective.extend_apply
    (fun _ _ h => Subtype.ext (h₁.injective (congrArg Subtype.val h))) _ _ x

/-- The gluing of `M` minus `i₁ 0` and `N` minus `i₂ 0` along the punctured charts. -/
noncomputable def puncturedGluing [T1Space M] [T1Space N] (h₁ : IsOpenEmbedding i₁)
    (h₂ : IsOpenEmbedding i₂) : Manifold.OpenGluing ({i₁ 0}ᶜ : Set M) ({i₂ 0}ᶜ : Set N) where
  U := ⟨range (puncturedChart h₁), (isOpenEmbedding_puncturedChart h₁).isOpen_range⟩
  V := ⟨range (puncturedChart h₂), (isOpenEmbedding_puncturedChart h₂).isOpen_range⟩
  σ := matching h₁ h₂
  τ := matching h₂ h₁
  σ_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (matching_puncturedChart h₁ h₂ x).symm⟩
  τ_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (matching_puncturedChart h₂ h₁ x).symm⟩
  τ_σ := by
    rintro _ ⟨x, rfl⟩
    rw [matching_puncturedChart, matching_puncturedChart]
    exact congrArg _ (Subtype.ext (inv_inv x.1))
  σ_τ := by
    rintro _ ⟨x, rfl⟩
    rw [matching_puncturedChart, matching_puncturedChart]
    exact congrArg _ (Subtype.ext (inv_inv x.1))
  continuousOn_σ := by
    rintro _ ⟨x, rfl⟩
    refine ((isOpenEmbedding_puncturedChart h₁).continuousAt_iff.1 ?_).continuousWithinAt
    exact (((isOpenEmbedding_puncturedChart h₂).continuous.comp continuous_puncturedInv).congr
      fun y => (matching_puncturedChart h₁ h₂ y).symm).continuousAt
  continuousOn_τ := by
    rintro _ ⟨x, rfl⟩
    refine ((isOpenEmbedding_puncturedChart h₂).continuousAt_iff.1 ?_).continuousWithinAt
    exact (((isOpenEmbedding_puncturedChart h₁).continuous.comp continuous_puncturedInv).congr
      fun y => (matching_puncturedChart h₂ h₁ y).symm).continuousAt

/-- In positive dimension there is a space covered by matched copies. -/
theorem exists_space_isMatched [T1Space M] [T1Space N] (h₁ : IsOpenEmbedding i₁)
    (h₂ : IsOpenEmbedding i₂) :
    ∃ (Q : Type (max u v)) (_ : TopologicalSpace Q) (j₁ : M → Q) (j₂ : N → Q),
      IsMatched i₁ i₂ j₁ j₂ := by
  let D := puncturedGluing h₁ h₂
  let q : D.Space := D.inl (puncturedChart h₁ (Classical.arbitrary _))
  let j₁ : M → D.Space := Function.extend Subtype.val D.inl fun _ => q
  let j₂ : N → D.Space := Function.extend Subtype.val D.inr fun _ => q
  have e₁ : ∀ m : ({i₁ 0}ᶜ : Set M), j₁ m = D.inl m := Subtype.val_injective.extend_apply _ _
  have e₂ : ∀ m : ({i₂ 0}ᶜ : Set N), j₂ m = D.inr m := Subtype.val_injective.extend_apply _ _
  have r₁ : j₁ '' {i₁ 0}ᶜ = range D.inl := by
    rw [← range_domRestrict, show ({i₁ 0}ᶜ : Set M).domRestrict j₁ = D.inl from funext e₁]
  have r₂ : j₂ '' {i₂ 0}ᶜ = range D.inr := by
    rw [← range_domRestrict, show ({i₂ 0}ᶜ : Set N).domRestrict j₂ = D.inr from funext e₂]
  refine ⟨D.Space, inferInstance, j₁, j₂, h₁, h₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ({i₁ 0}ᶜ : Set M).domRestrict j₁ = D.inl from funext e₁]
    exact D.isOpenEmbedding_inl
  · rw [show ({i₂ 0}ᶜ : Set N).domRestrict j₂ = D.inr from funext e₂]
    exact D.isOpenEmbedding_inr
  · rw [r₁, r₂]
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨a | b, rfl⟩ := D.surjective_proj p
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · rw [r₁, r₂]
    ext p
    constructor
    · rintro ⟨⟨a, rfl⟩, b, hb⟩
      obtain ⟨⟨x, rfl⟩, -⟩ := D.inl_eq_inr_iff.1 hb.symm
      exact ⟨_, ⟨x, x.2, rfl⟩, e₁ (puncturedChart h₁ x)⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨⟨_, (e₁ (puncturedChart h₁ ⟨x, hx⟩)).symm⟩,
        matching h₁ h₂ (puncturedChart h₁ ⟨x, hx⟩), ?_⟩
      exact (D.inr_σ (x := puncturedChart h₁ ⟨x, hx⟩) ⟨_, rfl⟩).trans (e₁ _).symm
  · intro x hx
    rw [show i₁ x = puncturedChart h₁ ⟨x, hx⟩ from rfl, e₁,
      show i₂ (inv x) = puncturedChart h₂ (puncturedInv ⟨x, hx⟩) from rfl, e₂,
      ← matching_puncturedChart h₁ h₂]
    exact (D.inr_σ (x := puncturedChart h₁ ⟨x, hx⟩) ⟨_, rfl⟩).symm

/-- The glued space is covered by matched copies which extend its two pieces. -/
theorem exists_isMatched [ProperSpace E] [T2Space M] [T2Space N] (h₁ : IsOpenEmbedding i₁)
    (h₂ : IsOpenEmbedding i₂) (e : Glued i₁ i₂ ≃ₜ P) :
    ∃ (j₁ : M → P) (j₂ : N → P), IsMatched i₁ i₂ j₁ j₂ ∧
      (∀ a, e (Quot.mk _ (.inl a)) = j₁ a) ∧ ∀ b, e (Quot.mk _ (.inr b)) = j₂ b := by
  obtain ⟨Q, _, j₁, j₂, h⟩ := exists_space_isMatched h₁ h₂
  obtain ⟨e', he₁, he₂⟩ := h.exists_homeomorph
  refine ⟨_, _, h.comp (e'.symm.trans e), fun a => ?_, fun b => ?_⟩
  · rw [Function.comp_apply, ← he₁]
    exact congrArg e (e'.symm_apply_apply _).symm
  · rw [Function.comp_apply, ← he₂]
    exact congrArg e (e'.symm_apply_apply _).symm

end Existence

end Checks.BallGluing
