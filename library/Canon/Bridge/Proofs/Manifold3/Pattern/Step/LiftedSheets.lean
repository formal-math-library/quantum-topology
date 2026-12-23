/-
The lifted triangulation of a cut surface drawn in the universal cover.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimArcs
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Basic

/-!
# The lifted complex is drawn on the lifted surface

A weight on a lifted simplex lies over a weight on the simplex below, and the sheet through the
points of the lifted vertices carries that weight into the universal cover.  Sheets of simplices
that share a vertex agree on the common face, so this draws the lifted complex: one to one, onto
what lies over the surface, locally finitely, and compatibly with the deck group.

## Main definitions and results

* `Manifold3.Pattern.LiftedSurface.shadow`: the weight below a weight.
* `Manifold3.Pattern.LiftedSurface.drawing`: the drawing.
* `Manifold3.Pattern.LiftedSurface.drawing_point`: the point of a lifted vertex.
* `Manifold3.Pattern.LiftedSurface.cell_eq_range`: the cell of a simplex is any sheet on it.
* `Manifold3.Pattern.LiftedSurface.support_drawing`: it fills the lifted surface.
* `Manifold3.Pattern.LiftedSurface.locallyFiniteCells_drawing`: it is locally finite.
* `Manifold3.Pattern.LiftedSurface.drawing_translate`: it commutes with the deck group.
-/

noncomputable section

open Set Topology Filter TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern.LiftedSurface

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {C : Canon.TwoSidedCut X} {deck : G ≃* Canon.deckTransformations p} {ι : Type} [Fintype ι]
  [DecidableEq ι] [DecidableEq G] {K : AbstractSimplicialComplex ι}
  {e : K.stdRealization ≃ₜ C.surface} (S : LiftedSurface C deck K e)

/-- The weight below a weight on lifted vertices. -/
def shadow (x : G × ι → ℝ) (i : ι) : ℝ := ∑ᶠ g, x (g, i)

/-- A continuous lift of a face through the points of some lifted vertices over it. -/
structure IsLift (t : Finset (G × ι)) {r : Finset ι} (σ : closedFace r → W) : Prop where
  /-- The vertices lie over the face. -/
  image_eq : t.image Prod.snd = r
  /-- It is a face. -/
  mem : r ∈ K.faces
  /-- The lift is continuous. -/
  continuous : Continuous σ
  /-- It lies over the face. -/
  proj : ∀ y, p (σ y) =
    e ⟨y.1, AbstractSimplicialComplex.closedFace_subset_realization K mem y.2⟩
  /-- It runs through the points of the vertices. -/
  apply_corner : ∀ v ∈ t, ∀ hv : v.2 ∈ r, σ (corner hv) = S.pointAt v

variable {S} {t t' : Finset (G × ι)} {r : Finset ι} {σ σ' : closedFace r → W}

/-- A lifted simplex has a lift. -/
theorem exists_isLift (ht : t ∈ simplices (liftFaces (smallFaces K) S.shift)) :
    ∃ σ : closedFace (t.image Prod.snd) → W, S.IsLift t σ := by
  obtain ⟨hmem, a, ha, hrel⟩ : t.image Prod.snd ∈ K.faces ∧
      ∃ a ∈ t, ∀ v ∈ t, v ≠ a → v.1 = a.1 * S.shift a.2 v.2 := by
    rcases ht with h | h
    · obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces h.1.1).1
      obtain ⟨a, ha, -⟩ := Finset.mem_image.1 hi
      exact ⟨h.1.1, a, ha, fun v hv hne => (fst_of_mem_liftFaces h ha hv hne.symm).2⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      refine ⟨by rw [Finset.image_singleton]; exact K.singleton_mem _, a,
        Finset.mem_singleton_self a, fun v hv hne => absurd (Finset.mem_singleton.1 hv) hne⟩
  obtain ⟨σ, hc, hp', hσ⟩ := S.exists_sheet _ hmem a.2 (Finset.mem_image_of_mem _ ha) a.1
  refine ⟨σ, rfl, hmem, hc, hp', fun v hv hv' => ?_⟩
  rw [hσ v.2 hv', pointAt]
  rcases eq_or_ne v a with rfl | hne
  · rw [S.shift_self, mul_one]
  · rw [hrel v hv hne]

/-- Its restriction to some of the vertices. -/
theorem IsLift.restrict (hσ : S.IsLift t σ) {s : Finset (G × ι)} (h : s ⊆ t) (hs : s.Nonempty) :
    S.IsLift s (σ ∘ Set.inclusion (AbstractSimplicialComplex.closedFace_mono
      (show s.image Prod.snd ⊆ r from hσ.image_eq ▸ Finset.image_subset_image h))) where
  image_eq := rfl
  mem := (K.isRelLowerSet_faces hσ.mem).2 (hσ.image_eq ▸ Finset.image_subset_image h)
    (hs.image _)
  continuous := hσ.continuous.comp (continuous_inclusion _)
  proj _ := hσ.proj _
  apply_corner v hv _ :=
    hσ.apply_corner v (h hv) (hσ.image_eq ▸ Finset.mem_image_of_mem _ (h hv))

/-- The translate of a lift. -/
theorem IsLift.translate (hσ : S.IsLift t σ) (g : G) :
    S.IsLift (t.image fun v => (g * v.1, v.2)) fun y => deck g • σ y where
  image_eq := by rw [Finset.image_image]; exact hσ.image_eq
  mem := hσ.mem
  continuous := (deck g).1.continuous.comp hσ.continuous
  proj y := ((deck g).2 _).trans (hσ.proj y)
  apply_corner v hv hv' := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [hσ.apply_corner u hu hv', pointAt, pointAt, map_mul, mul_smul]

variable (hp : Canon.IsUniversalCover p)
include hp

/-- **Lifts of one face that meet are equal**, and so are their vertices. -/
theorem IsLift.eq_of_apply_eq (hσ : S.IsLift t σ) (hσ' : S.IsLift t' σ') {y : closedFace r}
    (h : σ y = σ' y) : σ = σ' ∧ t = t' := by
  have := isPreconnected_iff_preconnectedSpace.1
    (AbstractSimplicialComplex.convex_closedFace (ι := ι) r).isPreconnected
  obtain rfl : σ = σ' := hp.isCoveringMap.eq_of_comp_eq hσ.continuous hσ'.continuous
    (funext fun z => (hσ.proj z).trans (hσ'.proj z).symm) y h
  have hsub : ∀ {a b : Finset (G × ι)}, S.IsLift a σ → S.IsLift b σ → a ⊆ b := fun ha hb v hv => by
    have hvr := ha.image_eq ▸ Finset.mem_image_of_mem Prod.snd hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (hb.image_eq.symm ▸ hvr)
    obtain ⟨g, i⟩ := w
    subst hwv
    have he := (ha.apply_corner v hv hvr).symm.trans (hb.apply_corner _ hw hvr)
    rwa [show v = (g, v.2) from Prod.ext (eq_of_deck_smul_eq hp rfl he) rfl]
  exact ⟨rfl, (hsub hσ hσ').antisymm (hsub hσ' hσ)⟩

/-- The vertices of a lift lie over different vertices. -/
theorem IsLift.injOn_snd (hσ : S.IsLift t σ) : InjOn Prod.snd (t : Set (G × ι)) := by
  rintro ⟨g, i⟩ hv ⟨g', j⟩ hw (rfl : i = j)
  have hi : i ∈ r := hσ.image_eq ▸ Finset.mem_image_of_mem Prod.snd hv
  exact Prod.ext (eq_of_deck_smul_eq (deck := deck) hp rfl
    ((hσ.apply_corner _ hv hi).symm.trans (hσ.apply_corner _ hw hi))) rfl

variable {x : G × ι → ℝ}

/-- Below a vertex of a simplex the shadow is the weight there. -/
theorem IsLift.shadow_snd (hσ : S.IsLift t σ) (hx : x ∈ weights t) {v : G × ι} (hv : v ∈ t) :
    shadow x v.2 = x v :=
  finsum_eq_single _ v.1 fun _ hg => hx.2.1 _ fun h =>
    hg (congrArg Prod.fst (hσ.injOn_snd hp h hv rfl))

omit hp in
/-- Off the face the shadow vanishes. -/
theorem IsLift.shadow_of_notMem (hσ : S.IsLift t σ) (hx : x ∈ weights t) {i : ι} (hi : i ∉ r) :
    shadow x i = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ => hx.2.1 _ fun h =>
    hi (hσ.image_eq ▸ Finset.mem_image_of_mem Prod.snd h)

/-- The shadow is a weight on the face. -/
theorem IsLift.shadow_mem (hσ : S.IsLift t σ) (hx : x ∈ weights t) :
    shadow x ∈ closedFace r := by
  refine ⟨⟨fun i => finsum_nonneg fun g => hx.1 _, ?_⟩, fun i hi => hσ.shadow_of_notMem hx hi⟩
  rw [← Finset.sum_subset r.subset_univ fun i _ hi => hσ.shadow_of_notMem hx hi, ← hx.2.2,
    ← hσ.image_eq, Finset.sum_image (hσ.injOn_snd hp)]
  exact Finset.sum_congr rfl fun v hv => hσ.shadow_snd hp hx hv

variable (S) in
/-- The point of a weight: where the sheet of its simplex carries its shadow. -/
def develop (x : G × ι → ℝ) : W :=
  haveI := hp.simplyConnectedSpace
  haveI : Nonempty W := inferInstance
  Classical.epsilon fun z => ∃ (t : Finset (G × ι)) (r : Finset ι) (σ : closedFace r → W),
    S.IsLift t σ ∧ x ∈ weights t ∧ ∃ y : closedFace r, (y : ι → ℝ) = shadow x ∧ σ y = z

/-- **Every sheet on a simplex of a weight gives its point.** -/
theorem IsLift.develop_eq (hσ : S.IsLift t σ) (hx : x ∈ weights t) :
    S.develop hp x = σ ⟨shadow x, hσ.shadow_mem hp hx⟩ := by
  obtain ⟨t', r', σ', hσ', hx', y, hy, hz⟩ : ∃ (t' : Finset (G × ι)) (r' : Finset ι)
      (σ' : closedFace r' → W), S.IsLift t' σ' ∧ x ∈ weights t' ∧
        ∃ y : closedFace r', (y : ι → ℝ) = shadow x ∧ σ' y = S.develop hp x :=
    @Classical.epsilon_spec W
      (fun z => ∃ (t' : Finset (G × ι)) (r' : Finset ι) (σ' : closedFace r' → W),
        S.IsLift t' σ' ∧ x ∈ weights t' ∧
          ∃ y : closedFace r', (y : ι → ℝ) = shadow x ∧ σ' y = z)
      ⟨_, t, r, σ, hσ, hx, ⟨_, hσ.shadow_mem hp hx⟩, rfl, rfl⟩
  have hi := weights_inter hx hx'
  obtain ⟨v, hv⟩ : (t ∩ t').Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
    simp [h, weights] at hi
  have h₁ := hσ.restrict (Finset.inter_subset_left (s₂ := t')) ⟨v, hv⟩
  have h₂ := hσ'.restrict (Finset.inter_subset_right (s₁ := t)) ⟨v, hv⟩
  have hv' := Finset.mem_image_of_mem Prod.snd hv
  obtain ⟨he, -⟩ := h₁.eq_of_apply_eq hp h₂
    ((h₁.apply_corner v hv hv').trans (h₂.apply_corner v hv hv').symm)
  refine hz.symm.trans (Eq.trans (congrArg σ' (Subtype.ext hy))
    (congrFun he ⟨shadow x, h₁.shadow_mem hp hi⟩).symm)

/-- It lies over the point of the shadow. -/
theorem IsLift.proj_develop (hσ : S.IsLift t σ) (hx : x ∈ weights t) :
    p (S.develop hp x) = e ⟨shadow x, AbstractSimplicialComplex.closedFace_subset_realization K
      hσ.mem (hσ.shadow_mem hp hx)⟩ := by
  rw [hσ.develop_eq hp hx, hσ.proj]

/-- The developing map is continuous on the weights of a simplex. -/
theorem IsLift.continuousOn_develop (hσ : S.IsLift t σ) :
    ContinuousOn (S.develop hp) (weights t) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hs : Continuous fun y : weights t =>
      (⟨shadow y.1, hσ.shadow_mem hp y.2⟩ : closedFace r) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have : ∀ y : weights t, shadow y.1 i = ∑ v ∈ t, if v.2 = i then y.1 v else 0 := fun y => by
      by_cases hi : i ∈ r
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hσ.image_eq.symm ▸ hi)
        rw [hσ.shadow_snd hp y.2 hv, Finset.sum_eq_single v
          (fun w hw hne => if_neg fun h => hne (hσ.injOn_snd hp hw hv h))
          (fun h => absurd hv h), if_pos rfl]
      · rw [hσ.shadow_of_notMem y.2 hi, Finset.sum_eq_zero fun v hv =>
          if_neg fun h => hi (by rw [← h, ← hσ.image_eq]; exact Finset.mem_image_of_mem _ hv)]
    simp only [this]
    refine continuous_finsetSum _ fun v _ => ?_
    split_ifs
    exacts [(continuous_apply v).comp continuous_subtype_val, continuous_const]
  exact (hσ.continuous.comp hs).congr fun y => (hσ.develop_eq hp y.2).symm

omit hp in
/-- The vertex below is in the support of the shadow. -/
private theorem mem_of_ne_zero (hσ : S.IsLift t σ) (hx : x ∈ weights t) {i : ι}
    (hi : shadow x i ≠ 0) : i ∈ r :=
  by_contra fun h => hi (hσ.shadow_of_notMem hx h)

/-- **The developing map is one to one.** -/
theorem injOn_develop : InjOn (S.develop hp) (body (liftFaces (smallFaces K) S.shift)) := by
  intro x hx x' hx' he
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
  obtain ⟨t', ht', hxt'⟩ := mem_iUnion₂.1 hx'
  obtain ⟨σ, hσ⟩ := exists_isLift ht
  obtain ⟨σ', hσ'⟩ := exists_isLift ht'
  obtain ⟨s, hs, hxs⟩ := exists_openWeights hxt
  obtain ⟨s', hs', hxs'⟩ := exists_openWeights hxt'
  have hne : ∀ {a : Finset (G × ι)} {y : G × ι → ℝ}, y ∈ openWeights a → a.Nonempty :=
    fun {a y} h => Finset.nonempty_iff_ne_empty.2 fun h0 => by
      simp [h0, openWeights, weights] at h
  have hτ := hσ.restrict hs (hne hxs)
  have hτ' := hσ'.restrict hs' (hne hxs')
  have hsh : shadow x = shadow x' := by
    have := (hτ.proj_develop hp hxs.1).symm.trans
      ((congrArg p he).trans (hτ'.proj_develop hp hxs'.1))
    exact congrArg Subtype.val (e.injective (Subtype.ext this))
  have key : ∀ {a : Finset (G × ι)} {rr : Finset ι} {τ : closedFace rr → W} {y : G × ι → ℝ},
      S.IsLift a τ → y ∈ openWeights a → ∀ {i}, i ∈ rr ↔ shadow y i ≠ 0 :=
    fun {a rr τ y} hτ hy {i} => ⟨fun hi => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hτ.image_eq.symm ▸ hi)
      rw [hτ.shadow_snd hp hy.1 hv]
      exact (hy.2 v hv).ne', mem_of_ne_zero hτ hy.1⟩
  have hr : s.image Prod.snd = s'.image Prod.snd := Finset.ext fun i =>
    (key hτ hxs).trans (hsh ▸ (key hτ' hxs').symm)
  obtain ⟨σ'', hτ'', h''⟩ : ∃ σ'' : closedFace (s.image Prod.snd) → W,
      S.IsLift s' σ'' ∧ S.develop hp x' = σ'' ⟨shadow x, hτ.shadow_mem hp hxs.1⟩ := by
    refine ⟨fun y => _, ⟨hr.symm, hτ.mem, ?_, fun y => hτ'.proj ⟨y.1, hr ▸ y.2⟩, ?_⟩, ?_⟩
    · exact hτ'.continuous.comp (continuous_subtype_val.subtype_mk _)
    · exact fun v hv hv' => hτ'.apply_corner v hv (hr ▸ hv')
    · rw [hτ'.develop_eq hp hxs'.1]
      exact congrArg _ (Subtype.ext hsh.symm)
  obtain ⟨-, rfl⟩ := hτ.eq_of_apply_eq hp hτ''
    ((hτ.develop_eq hp hxs.1).symm.trans (he.trans h''))
  funext v
  by_cases hv : v ∈ s
  · rw [← hτ.shadow_snd hp hxs.1 hv, hsh, hτ'.shadow_snd hp hxs'.1 hv]
  · rw [hxs.1.2.1 v hv, hxs'.1.2.1 v hv]

variable (S) in
/-- **The lifted complex is drawn.** -/
def drawing : Drawing (liftFaces (smallFaces K) S.shift) W where
  map := S.develop hp
  continuousOn _ ht :=
    let ⟨_, hσ⟩ := exists_isLift ht
    hσ.continuousOn_develop hp
  injOn := injOn_develop hp

/-- A lifted vertex is drawn at its point. -/
theorem drawing_point (v : G × ι) : (S.drawing hp).point v = S.pointAt v := by
  obtain ⟨σ, hσ⟩ := exists_isLift (S := S) (t := {v}) (.inr (Finset.card_singleton v))
  have hv : Pi.single v (1 : ℝ) ∈ weights ({v} : Finset (G × ι)) :=
    ⟨fun w => by rw [Pi.single_apply]; split_ifs <;> norm_num,
      fun w hw => Pi.single_eq_of_ne (by simpa using hw) _, by simp⟩
  have hv' : v.2 ∈ ({v} : Finset (G × ι)).image Prod.snd :=
    Finset.mem_image_of_mem _ (Finset.mem_singleton_self v)
  refine (hσ.develop_eq hp hv).trans
    ((congrArg σ (Subtype.ext (funext fun i => ?_))).trans
      (hσ.apply_corner v (Finset.mem_singleton_self v) hv'))
  show shadow _ i = (Pi.single v.2 1 : ι → ℝ) i
  rcases eq_or_ne i v.2 with rfl | hi
  · rw [hσ.shadow_snd hp hv (Finset.mem_singleton_self v), Pi.single_eq_same, Pi.single_eq_same]
  · rw [hσ.shadow_of_notMem hv (by simpa using hi), Pi.single_eq_of_ne hi]

/-- **The cell of a simplex is any sheet on it.** -/
theorem cell_eq_range (hσ : S.IsLift t σ) : (S.drawing hp).cell t = range σ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (hσ.develop_eq hp hx).symm⟩
  rintro _ ⟨y, rfl⟩
  let x : G × ι → ℝ := fun v => if v ∈ t then y.1 v.2 else 0
  have hx : x ∈ weights t := by
    refine ⟨fun v => ?_, fun v hv => if_neg hv, ?_⟩
    · simp only [x]
      split_ifs
      exacts [y.2.1.1 _, le_rfl]
    · rw [Finset.sum_congr rfl fun v hv => if_pos hv, ← Finset.sum_image (hσ.injOn_snd hp),
        hσ.image_eq, Finset.sum_subset r.subset_univ fun i _ hi => y.2.2 i hi]
      exact y.2.1.2
  refine ⟨x, hx, (hσ.develop_eq hp hx).trans (congrArg σ (Subtype.ext (funext fun i => ?_)))⟩
  by_cases hi : i ∈ r
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hσ.image_eq.symm ▸ hi)
    exact (hσ.shadow_snd hp hx hv).trans (if_pos hv)
  · exact (hσ.shadow_of_notMem hx hi).trans (y.2.2 i hi).symm

/-- **The drawing commutes with the deck group.** -/
theorem drawing_translate (g : G) (ht : t ∈ simplices (liftFaces (smallFaces K) S.shift))
    (hx : x ∈ weights t) :
    (S.drawing hp).map (fun v => x (g⁻¹ * v.1, v.2)) = deck g • (S.drawing hp).map x := by
  obtain ⟨σ, hσ⟩ := exists_isLift ht
  have hinj : ∀ a b : G × ι, (g * a.1, a.2) = (g * b.1, b.2) → a = b := fun a b h =>
    Prod.ext (mul_left_cancel (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  have hx' : (fun v => x (g⁻¹ * v.1, v.2)) ∈ weights (t.image fun v => (g * v.1, v.2)) := by
    refine ⟨fun v => hx.1 _, fun v hv => hx.2.1 _ fun h =>
      hv (Finset.mem_image.2 ⟨_, h, by simp⟩), ?_⟩
    rw [Finset.sum_image fun a _ b _ => hinj a b]
    simpa using hx.2.2
  show S.develop hp _ = _ • S.develop hp x
  rw [(hσ.translate g).develop_eq hp hx', hσ.develop_eq hp hx]
  refine congrArg (fun y => deck g • σ y) (Subtype.ext (funext fun i => ?_))
  exact finsum_comp_equiv (Equiv.mulLeft g⁻¹) (f := fun h => x (h, i))

/-- **The drawing fills the lifted surface.** -/
theorem support_drawing [LocallyPathConnectedSpace W]
    (hK : IsTopologicalManifold 2 K.stdRealization) :
    (S.drawing hp).support = p ⁻¹' C.surface := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    obtain ⟨σ, hσ⟩ := exists_isLift ht
    show p (S.develop hp x) ∈ C.surface
    rw [hσ.proj_develop hp hxt]
    exact Subtype.prop _
  have := hp.simplyConnectedSpace
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 (e.symm ⟨p z, hz⟩).2
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs).1
  obtain ⟨σ, hσc, hσp, hσ⟩ := S.exists_sheet s hs a ha 1
  have hpy : p (σ ⟨_, hy⟩) = p z := by
    rw [hσp]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p z, hz⟩)
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap hpy.symm
  obtain ⟨g, rfl⟩ := deck.surjective δ
  have hinj : ∀ k l : ι, (g * S.shift a k, k) = (g * S.shift a l, l) → k = l :=
    fun k l h => congrArg Prod.snd h
  set t := s.image fun k => (g * S.shift a k, k)
  have him : t.image Prod.snd = s := by simp [t, Finset.image_image, Function.comp_def]
  have hlift : S.IsLift t fun y => deck g • σ y :=
    ⟨him, hs, (deck g).1.continuous.comp hσc,
      fun y => ((deck g).2 _).trans (hσp y), fun v hv hv' => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
        rw [hσ k hk, one_mul, pointAt, map_mul, mul_smul]⟩
  refine (S.drawing hp).cell_subset_support ?_
    ((cell_eq_range hp hlift).ge ⟨⟨_, hy⟩, hδ⟩)
  have h3 := card_le_three_of_surface K hK hs
  have hcard : t.card = s.card := Finset.card_image_of_injective _ fun k l h => hinj k l h
  rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 from by
    have := Finset.card_pos.2 ⟨a, ha⟩; omega) with h | h
  · exact .inr (hcard.trans h)
  refine .inl ⟨him.symm ▸ ⟨hs, h⟩, hlift.injOn_snd hp, fun u hu v hv hne => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
  have hkl : k ≠ l := fun h => hne (h ▸ rfl)
  have hkl' : ({k, l} : Finset ι) ⊆ s := Finset.insert_subset hk (Finset.singleton_subset_iff.2 hl)
  obtain ⟨τ, hτc, hτp, hτ⟩ := S.exists_sheet s hs k hk (g * S.shift a k)
  have hlift' : S.IsLift (s.image fun i => (g * S.shift a k * S.shift k i, i)) τ :=
    ⟨by simp [Finset.image_image, Function.comp_def], hs, hτc, hτp, fun v hv hv' => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      rw [hτ i hi, pointAt]⟩
  obtain ⟨-, heq⟩ := hlift.eq_of_apply_eq hp hlift'
    ((hlift.apply_corner _ hu hk).trans ((hlift'.apply_corner _ (Finset.mem_image.2
      ⟨k, hk, by rw [S.shift_self, mul_one]⟩) hk)).symm)
  obtain ⟨i, -, hi'⟩ := Finset.mem_image.1 (heq ▸ hv)
  obtain rfl : i = l := congrArg Prod.snd hi'
  exact (congrArg Prod.fst hi').symm

/-- **The drawing is locally finite.** -/
theorem locallyFiniteCells_drawing [T2Space X] [LocallyPathConnectedSpace W]
    [LocallyCompactSpace W] : (S.drawing hp).LocallyFiniteCells := fun z => by
  obtain ⟨N, hN, hNz⟩ := exists_compact_mem_nhds z
  refine ⟨N, hNz, ?_⟩
  let B := {t : Finset (G × ι) |
    (∃ i, ((1 : G), i) ∈ t) ∧ ∃ (r : Finset ι) (σ : closedFace r → W), S.IsLift t σ}
  have hB : B.Finite := by
    refine (finite_iUnion fun q : ι × Finset ι => Set.Subsingleton.finite
      (s := {t : Finset (G × ι) | ((1 : G), q.1) ∈ t ∧
        ∃ σ : closedFace q.2 → W, S.IsLift t σ}) ?_).subset
      fun t ⟨⟨i, hi⟩, r, σ, hσ⟩ => mem_iUnion.2 ⟨(i, r), hi, σ, hσ⟩
    rintro t ⟨hi, σ, hσ⟩ t' ⟨hi', σ', hσ'⟩
    have hr : q.1 ∈ q.2 := hσ.image_eq ▸ Finset.mem_image_of_mem Prod.snd hi
    exact (hσ.eq_of_apply_eq hp hσ' ((hσ.apply_corner _ hi hr).trans
      (hσ'.apply_corner _ hi' hr).symm)).2
  have hfin : ∀ t ∈ B, {g : G | ((deck g • ·) '' (S.drawing hp).cell t ∩ N).Nonempty}.Finite := by
    rintro t ⟨-, r, σ, hσ⟩
    have : CompactSpace (closedFace r) :=
      isCompact_iff_compactSpace.1 (AbstractSimplicialComplex.isCompact_closedFace _)
    rw [cell_eq_range hp hσ]
    refine ((AnnulusLemma.finite_deck_meets hp (isCompact_range hσ.continuous)
      hN).preimage deck.injective.injOn).subset ?_
    rintro g ⟨w, ⟨y, hy, rfl⟩, hw⟩
    exact ⟨y, hy, hw⟩
  refine Finite.of_finite_image ((hB.biUnion fun t ht =>
    (hfin t ht).image fun g => t.image fun v => (g * v.1, v.2)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨⟨t, ht⟩, ⟨w, hw, hwN⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_isLift ht
  obtain ⟨⟨g, i⟩, hgi⟩ : t.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨x, hx, -⟩ := hw
    simp [h, weights] at hx
  set t₀ := t.image fun v => (g⁻¹ * v.1, v.2)
  have h₀ : S.IsLift t₀ fun y => deck g⁻¹ • σ y := hσ.translate g⁻¹
  have hback : t = t₀.image fun v => (g * v.1, v.2) := by
    simp [t₀, Finset.image_image, Function.comp_def]
  refine mem_iUnion₂.2 ⟨t₀, ⟨⟨i, Finset.mem_image.2 ⟨_, hgi, by simp⟩⟩, _, _, h₀⟩, g,
    ⟨w, ?_, hwN⟩, hback.symm⟩
  rw [cell_eq_range hp h₀]
  dsimp only at hw
  rw [cell_eq_range hp hσ] at hw
  obtain ⟨y, rfl⟩ := hw
  exact ⟨_, mem_range_self y, show deck g • deck g⁻¹ • σ y = σ y by
    rw [map_inv, smul_inv_smul]⟩

end Manifold3.Pattern.LiftedSurface

end
