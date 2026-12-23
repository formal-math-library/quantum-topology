import Canon.Lemmas.ComplementaryLemmas.EtalePush.GeometricFibre
import Canon.Lemmas.ComplementaryLemmas.EtalePush.TorsionValues
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Trace
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Characters of the torsion near a geometric point

Let `E_N` be the kernel of multiplication by `N`, and finite étale. A character of `E_N` that
vanishes over a geometric point vanishes near the point
(`ComplementaryLemmas.TorsionStalk.exists_map_eq_zero`), and the characters over the point extend to a
neighbourhood, compatibly with their addition (`ComplementaryLemmas.TorsionStalk.exists_extend`).
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas.TorsionStalk

/-- If each of finitely many sieves contains a neighbourhood of a point, then they have one in
common. -/
lemma exists_forall_mem {C : Type*} [Category* C] {J : GrothendieckTopology C}
    (Φ : GrothendieckTopology.Point J) {I : Type*} [Finite I] {V : C} {v : Φ.fiber.obj V}
    {R : I → Sieve V} (h : ∀ i, ∃ (V' : C) (f : V' ⟶ V) (v' : Φ.fiber.obj V'),
      Φ.fiber.map f v' = v ∧ R i f) :
    ∃ (V' : C) (f : V' ⟶ V) (v' : Φ.fiber.obj V'), Φ.fiber.map f v' = v ∧ ∀ i, R i f := by
  cases nonempty_fintype I
  classical
  suffices H : ∀ s : Finset I, ∃ (V' : C) (f : V' ⟶ V) (v' : Φ.fiber.obj V'),
      Φ.fiber.map f v' = v ∧ ∀ i ∈ s, R i f by
    obtain ⟨V', f, v', hv', hf⟩ := H Finset.univ
    exact ⟨V', f, v', hv', fun i ↦ hf i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨V, 𝟙 V, v, by simp, by simp⟩
  | insert i s _ ih =>
    obtain ⟨V₁, f₁, v₁, hv₁, hf₁⟩ := ih
    obtain ⟨V₂, f₂, v₂, hv₂, hf₂⟩ := h i
    obtain ⟨⟨V', v'⟩, g₁, g₂, hg⟩ := IsCofiltered.cospan
      (CategoryOfElements.homMk ⟨V₁, v₁⟩ ⟨V, v⟩ f₁ hv₁)
      (CategoryOfElements.homMk ⟨V₂, v₂⟩ ⟨V, v⟩ f₂ hv₂)
    have hg' : g₁.1 ≫ f₁ = g₂.1 ≫ f₂ := congrArg Subtype.val hg
    refine ⟨V', g₁.1 ≫ f₁, v', ?_, ?_⟩
    · exact (g₁ ≫ CategoryOfElements.homMk ⟨V₁, v₁⟩ ⟨V, v⟩ f₁ hv₁).2
    · intro j hj
      obtain rfl | hj := Finset.mem_insert.1 hj
      · rw [hg']
        exact (R j).downward_closed hf₂ _
      · exact (R j).downward_closed (hf₁ j hj) _

variable {S : Scheme.{u}}

/-- For a map `U → V` over `S`, the product `T ×_S U` is the pull-back of `T ×_S V`. -/
lemma isPullback_whiskerLeft_left (T : Over S) {U V : Over S} (f : U ⟶ V) :
    IsPullback (T ◁ f).left (snd T U).left (snd T V).left f.left := by
  refine .of_right (h₁₂ := (fst T V).left) (h₂₂ := V.hom) (v₁₃ := T.hom) ?_ ?_
    (IsPullback.of_hasPullback T.hom V.hom)
  · rw [Over.w f, ← Over.comp_left, whiskerLeft_fst]
    exact IsPullback.of_hasPullback T.hom U.hom
  · rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ S}

/-- Let `T` be finite over `S` and `v` a geometric point of `V`. A closed subset of `T ×_S V`
without points over `v` has no points over a neighbourhood of `v`. -/
lemma exists_notMem_of_isClosed (T : Over S) [IsFinite T.hom] {V : S.Etale}
    (v : (pointSmallEtale x).fiber.obj V) {C : Set (T ⊗ (Etale.forget S).obj V).left}
    (hC : IsClosed C) (h : ∀ z, (T ◁ v).left z ∉ C) :
    ∃ (V' : S.Etale) (f : V' ⟶ V) (v' : (pointSmallEtale x).fiber.obj V'),
      (pointSmallEtale x).fiber.map f v' = v ∧
        ∀ z, (T ◁ (Etale.forget S).map f).left z ∉ C := by
  let r := (snd T ((Etale.forget S).obj V)).left
  have : IsFinite r := inferInstanceAs (IsFinite (pullback.snd T.hom V.hom))
  have hv : v.left (default : Spec (.of Ω)) ∉ r '' C := by
    rintro ⟨z, hz, hz'⟩
    obtain ⟨z', rfl, -⟩ := exists_preimage_of_isPullback (isPullback_whiskerLeft_left T v) z
      (default : Spec (.of Ω)) hz'
    exact h z' hz
  let W : V.left.Opens := ⟨(r '' C)ᶜ, (r.isClosedMap _ hC).isOpen_compl⟩
  let v₀ : Spec (.of Ω) ⟶ V.left := v.left
  have hv₀ : Set.range v₀ ⊆ Set.range W.ι := by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t default]
    exact ⟨⟨_, hv⟩, rfl⟩
  let k : Spec (.of Ω) ⟶ W.toScheme := IsOpenImmersion.lift W.ι v₀ hv₀
  have hk : k ≫ W.ι = v₀ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨etaleOpen V W, etaleOpen.ι V W, Over.homMk k ?_, Over.OverMorphism.ext hk, fun z hz ↦ ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) hk).trans (Over.w v))
  · let z' : W := (snd T ((Etale.forget S).obj (etaleOpen V W))).left z
    refine z'.2 ⟨_, hz, ?_⟩
    exact congrArg (fun k ↦ k z) (isPullback_whiskerLeft_left T
      ((Etale.forget S).map (etaleOpen.ι V W))).w

section Graph

variable {T V : Over S} (s : V ⟶ T)

/-- The graph of a map to an étale scheme is an open immersion. -/
lemma isOpenImmersion_lift_id [AlgebraicGeometry.Etale T.hom] :
    IsOpenImmersion (lift s (𝟙 V)).left := by
  have h : (lift s (𝟙 V)).left ≫ (snd T V).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_snd]
    rfl
  have : AlgebraicGeometry.Etale (snd T V).left :=
    inferInstanceAs (AlgebraicGeometry.Etale (pullback.snd T.hom V.hom))
  have : AlgebraicGeometry.Etale ((lift s (𝟙 V)).left ≫ (snd T V).left) := by
    rw [h]
    infer_instance
  have : AlgebraicGeometry.Etale (lift s (𝟙 V)).left := .of_comp _ (snd T V).left
  have : Mono (lift s (𝟙 V)).left := mono_of_mono_fac h
  exact .of_flat_of_mono _

/-- The graph of a map to a separated scheme is closed. -/
lemma isClosed_range_lift_id [IsSeparated T.hom] : IsClosed (Set.range (lift s (𝟙 V)).left) := by
  have h : (lift s (𝟙 V)).left ≫ (snd T V).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_snd]
    rfl
  have : IsSeparated (snd T V).left := inferInstanceAs (IsSeparated (pullback.snd T.hom V.hom))
  have : IsClosedImmersion ((lift s (𝟙 V)).left ≫ (snd T V).left) := by
    rw [h]
    infer_instance
  have : IsClosedImmersion (lift s (𝟙 V)).left := .of_comp _ (snd T V).left
  exact (lift s (𝟙 V)).left.isClosedEmbedding.isClosed_range

/-- If the pairs `(t, w)` of two maps lie on the graph of `s`, then `t = s w`. -/
lemma eq_comp_of_range_subset [AlgebraicGeometry.Etale T.hom] {Z : Over S} (t : Z ⟶ T) (w : Z ⟶ V)
    (h : Set.range (lift t w).left ⊆ Set.range (lift s (𝟙 V)).left) : t = w ≫ s := by
  have := isOpenImmersion_lift_id s
  let k := IsOpenImmersion.lift (lift s (𝟙 V)).left (lift t w).left h
  have hk : k ≫ (lift s (𝟙 V)).left = (lift t w).left := IsOpenImmersion.lift_fac _ _ _
  have h1 : k = w.left := by
    have := congrArg (· ≫ (snd T V).left) hk
    simp only [Category.assoc, ← Over.comp_left, lift_snd] at this
    exact (Category.comp_id _).symm.trans this
  refine Over.OverMorphism.ext ?_
  have := congrArg (· ≫ (fst T V).left) hk
  simp only [Category.assoc, ← Over.comp_left, lift_fst] at this
  rw [← this, h1]
  rfl

end Graph

variable (E : CommGrp (Over S)) (N : ℕ)

variable {E N} in
/-- A character of the torsion that vanishes over a geometric point vanishes near the point. -/
lemma exists_map_eq_zero [IsFinite (torsionScheme E N).hom] {V : S.Etale}
    (v : (pointSmallEtale x).fiber.obj V) {χ : torsionDual E N ((Etale.forget S).obj V)}
    (h : torsionDual.map E N v χ = 0) :
    ∃ (V' : S.Etale) (f : V' ⟶ V) (v' : (pointSmallEtale x).fiber.obj V'),
      (pointSmallEtale x).fiber.map f v' = v ∧
        torsionDual.map E N ((Etale.forget S).map f) χ = 0 := by
  obtain ⟨V', f, v', hv', hf⟩ := exists_notMem_of_isClosed (torsionScheme E N) v
    (C := {z | χ.1 z ≠ 0}) (χ.2.1.isOpen_fiber 0).isClosed_compl
    fun z hz ↦ hz (congrFun (congrArg Subtype.val h) z)
  exact ⟨V', f, v', hv', Subtype.ext (funext fun z ↦ not_not.1 (hf z))⟩

instance finite_torsionPoints [IsFinite (torsionScheme E N).hom] :
    Finite (torsionPoints E N (Over.mk x)) := by
  refine .of_injective (β := {y : Spec (.of Ω) ⟶ _ // y ≫ (torsionScheme E N).hom = x})
    (fun a ↦ ⟨_, Over.w (torsionScheme.point a.1 (TorsionValues.torsionPoints_pow a))⟩)
    fun a b h ↦ Subtype.ext ?_
  rw [← torsionScheme.point_ι a.1 (TorsionValues.torsionPoints_pow a),
    Over.OverMorphism.ext (congrArg Subtype.val h), torsionScheme.point_ι]

variable (x) in
/-- Near a geometric point the torsion has sections through all of its points, and they form a
group. -/
lemma exists_torsion_sections [IsFinite (torsionScheme E N).hom]
    [AlgebraicGeometry.Etale (torsionScheme E N).hom] :
    ∃ (V : S.Etale) (v : Over.mk x ⟶ (Etale.forget S).obj V)
      (s : torsionPoints E N (Over.mk x) → ((Etale.forget S).obj V ⟶ torsionScheme E N)),
      (∀ a, v ≫ s a ≫ torsionScheme.ι E N = a.1) ∧
        ∀ a b, (s a ≫ torsionScheme.ι E N) * (s b ≫ torsionScheme.ι E N) =
          s (a * b) ≫ torsionScheme.ι E N := by
  let T : S.Etale := Etale.mk (torsionScheme E N).hom
  let P (a : torsionPoints E N (Over.mk x)) : Over.mk x ⟶ torsionScheme E N :=
    torsionScheme.point a.1 (TorsionValues.torsionPoints_pow a)
  have hP (a) : P a ≫ torsionScheme.ι E N = a.1 := torsionScheme.point_ι _ _
  cases nonempty_fintype (torsionPoints E N (Over.mk x))
  classical
  let t (a) : (pointSmallEtale x).fiber.Elements := ⟨T, P a⟩
  obtain ⟨⟨V, v⟩, h⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image t)
  let g (a) := (h (Finset.mem_image_of_mem t (Finset.mem_univ a))).some
  let v₀ : Over.mk x ⟶ (Etale.forget S).obj V := v
  let s (a) : (Etale.forget S).obj V ⟶ torsionScheme E N := (Etale.forget S).map (g a).1
  have hs (a) : v₀ ≫ s a = P a := (g a).2
  have hm (a b) : ((s a ≫ torsionScheme.ι E N) * (s b ≫ torsionScheme.ι E N)) ^ N = 1 := by
    rw [mul_pow, ← MonObj.comp_pow, torsionScheme.ι_pow, MonObj.comp_one, ← MonObj.comp_pow,
      torsionScheme.ι_pow, MonObj.comp_one, _root_.one_mul]
  let m (a b) : V ⟶ T := MorphismProperty.Over.homMk (torsionScheme.point _ (hm a b)).left
    (Over.w (torsionScheme.point _ (hm a b)))
  have hm' (a b) : v₀ ≫ torsionScheme.point _ (hm a b) = P (a * b) := by
    rw [← cancel_mono (torsionScheme.ι E N), Category.assoc, torsionScheme.point_ι, hP,
      MonObj.comp_mul, ← Category.assoc, ← Category.assoc, hs, hs, hP, hP]
    rfl
  let R (p : torsionPoints E N (Over.mk x) × torsionPoints E N (Over.mk x)) : Sieve V :=
    { arrows V' f := f ≫ m p.1 p.2 = f ≫ (g (p.1 * p.2)).1
      downward_closed := by
        intro V' V'' f hf e
        rw [Category.assoc, hf, Category.assoc] }
  obtain ⟨V', f, v', hv', hf⟩ := exists_forall_mem (pointSmallEtale x) (v := v) (R := R) fun p ↦ by
    obtain ⟨⟨V', v'⟩, k, hk⟩ := IsCofilteredOrEmpty.cone_maps
      (CategoryOfElements.homMk ⟨V, v⟩ (t (p.1 * p.2)) (m p.1 p.2) (hm' _ _)) (g (p.1 * p.2))
    exact ⟨V', k.1, v', k.2, congrArg Subtype.val hk⟩
  let w : Over.mk x ⟶ (Etale.forget S).obj V' := v'
  refine ⟨V', w, fun a ↦ (Etale.forget S).map f ≫ s a, fun a ↦ ?_, fun a b ↦ ?_⟩
  · have h1 : w ≫ (Etale.forget S).map f = v₀ := hv'
    rw [Category.assoc, reassoc_of% h1, reassoc_of% (hs a), hP]
  · have h1 : (Etale.forget S).map f ≫ torsionScheme.point _ (hm a b) =
        (Etale.forget S).map f ≫ s (a * b) := congrArg (Etale.forget S).map (hf (a, b))
    beta_reduce
    rw [← h1, Category.assoc, Category.assoc, Category.assoc, torsionScheme.point_ι,
      MonObj.comp_mul]

variable (x) in
/-- Near a geometric point, the torsion is the constant group of its points over the geometric
point. -/
lemma exists_torsion_partition [IsFinite (torsionScheme E N).hom]
    [AlgebraicGeometry.Etale (torsionScheme E N).hom] :
    ∃ (V : S.Etale) (v : Over.mk x ⟶ (Etale.forget S).obj V)
      (α : (torsionScheme E N ⊗ (Etale.forget S).obj V).left → torsionPoints E N (Over.mk x)),
      IsLocallyConstant α ∧
      (∀ c, α ((torsionScheme E N ◁ v).left (TorsionValues.torsionPoint c)) = c) ∧
      ∀ (U : Over S) (w : U ⟶ (Etale.forget S).obj V) (p q r : U ⟶ torsionScheme E N),
        (p ≫ torsionScheme.ι E N) * (q ≫ torsionScheme.ι E N) = r ≫ torsionScheme.ι E N →
          ∀ t, α ((lift p w).left t) * α ((lift q w).left t) = α ((lift r w).left t) := by
  obtain ⟨V, v, s, hs, hm⟩ := exists_torsion_sections (x := x) E N
  let W (a) := Set.range (lift (s a) (𝟙 ((Etale.forget S).obj V))).left
  have hW (a) : IsOpen (W a) :=
    have := isOpenImmersion_lift_id (s a)
    (lift (s a) (𝟙 _)).left.isOpenEmbedding.isOpen_range
  have hW' (a) : IsClosed (W a) := isClosed_range_lift_id (s a)
  have hC : IsOpen {z | ∃! a, z ∈ W a} := by
    refine isOpen_iff_forall_mem_open.2 fun z ⟨a, ha, ha'⟩ ↦
      ⟨W a ∩ ⋂ (b) (_ : b ≠ a), (W b)ᶜ, fun z' hz' ↦ ⟨a, hz'.1, fun b hb ↦ ?_⟩,
        (hW a).inter (isOpen_iInter_of_finite fun b ↦ isOpen_iInter_of_finite fun _ ↦
          (hW' b).isOpen_compl), ha, Set.mem_iInter₂.2 fun b hab hb ↦ hab (ha' b hb)⟩
    exact by_contra fun hab ↦ Set.mem_iInter₂.1 hz'.2 b hab hb
  have hjs {Z : Over S} (k : Z ⟶ (Etale.forget S).obj V) (a) :
      k ≫ lift (s a) (𝟙 _) = lift (k ≫ s a) k := by rw [comp_lift, Category.comp_id]
  have hv₀ (c) : (torsionScheme E N ◁ v).left (TorsionValues.torsionPoint c) =
      (lift (v ≫ s c) v).left (IsLocalRing.closedPoint Ω) := by
    have h : torsionScheme.point c.1 (TorsionValues.torsionPoints_pow c) = v ≫ s c := by
      rw [← cancel_mono (torsionScheme.ι E N), torsionScheme.point_ι, Category.assoc, hs]
    have h' : lift (torsionScheme.point c.1 (TorsionValues.torsionPoints_pow c)) (𝟙 _) ≫
        torsionScheme E N ◁ v = lift (v ≫ s c) v := by
      rw [lift_whiskerLeft, Category.id_comp, h]
    exact congrArg (fun k ↦ k.left (IsLocalRing.closedPoint Ω)) h'
  have hvW (c) : (torsionScheme E N ◁ v).left (TorsionValues.torsionPoint c) ∈ W c := by
    rw [hv₀]
    exact ⟨v.left (IsLocalRing.closedPoint Ω),
      congrArg (fun k ↦ k.left (IsLocalRing.closedPoint Ω)) (hjs v c)⟩
  have hv (z) : ∃! a, (torsionScheme E N ◁ v).left z ∈ W a := by
    obtain ⟨c, rfl⟩ := TorsionValues.torsionPoint_surjective z
    refine ⟨c, hvW c, fun b hb ↦ Subtype.ext ?_⟩
    rw [hv₀] at hb
    rw [← hs b, ← Category.assoc, ← eq_comp_of_range_subset (s b) (v ≫ s c) v, Category.assoc, hs]
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum Ω) t (IsLocalRing.closedPoint Ω)]
  obtain ⟨V', f, v', hv', hf⟩ := exists_notMem_of_isClosed (torsionScheme E N) (x := x) (V := V) v
    hC.isClosed_compl fun z hz ↦ hz (hv z)
  let F := (Etale.forget S).map f
  choose α hα hα' using fun z ↦ not_not.1 (hf z)
  refine ⟨V', v', α, IsLocallyConstant.iff_isOpen_fiber.2 fun a ↦ ?_, fun c ↦ (hα' _ _ ?_).symm,
    fun U w p q r h t ↦ hα' _ _ ?_⟩
  · have h : α ⁻¹' {a} = (torsionScheme E N ◁ F).left ⁻¹' W a :=
      Set.ext fun z ↦ ⟨fun hz ↦ hz ▸ hα z, fun hz ↦ (hα' z a hz).symm⟩
    rw [h]
    exact (hW a).preimage (torsionScheme E N ◁ F).left.continuous
  · have h : torsionScheme E N ◁ (show Over.mk x ⟶ _ from v') ≫ torsionScheme E N ◁ F =
        torsionScheme E N ◁ v := by
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (torsionScheme E N ◁ ·) hv'
    have h1 := hvW c
    rwa [← h] at h1
  · let τ : Over.mk (U.left.fromSpecResidueField t ≫ U.hom) ⟶ U :=
      Over.homMk (U.left.fromSpecResidueField t)
    have hτ (p : U ⟶ torsionScheme E N) (u) : (lift (τ ≫ p) (τ ≫ w ≫ F)).left u =
        (torsionScheme E N ◁ F).left ((lift p w).left t) := by
      have h1 : lift (τ ≫ p) (τ ≫ w ≫ F) = τ ≫ lift p w ≫ torsionScheme E N ◁ F := by
        rw [lift_whiskerLeft, comp_lift]
      refine (congrArg (fun k ↦ k.left u) h1).trans ?_
      exact congrArg (fun t ↦ (torsionScheme E N ◁ F).left ((lift p w).left t))
        (Scheme.fromSpecResidueField_apply t u)
    have key (p : U ⟶ torsionScheme E N) : τ ≫ p = (τ ≫ w ≫ F) ≫ s (α ((lift p w).left t)) :=
      eq_comp_of_range_subset _ _ _ (by
        rintro _ ⟨u, rfl⟩
        rw [hτ]
        exact hα _)
    have hr : τ ≫ r = (τ ≫ w ≫ F) ≫ s (α ((lift p w).left t) * α ((lift q w).left t)) := by
      rw [← cancel_mono (torsionScheme.ι E N), Category.assoc, ← h, MonObj.comp_mul,
        ← Category.assoc, ← Category.assoc, key p, key q]
      generalize τ ≫ w ≫ F = k
      rw [Category.assoc, Category.assoc, ← MonObj.comp_mul, hm, Category.assoc]
    refine ⟨(τ ≫ w ≫ F).left (IsLocalRing.closedPoint _),
      Eq.trans ?_ (hτ r (IsLocalRing.closedPoint _))⟩
    rw [hr]
    exact congrArg (fun k : Over.mk (U.left.fromSpecResidueField t ≫ U.hom) ⟶ _ ↦
      k.left (IsLocalRing.closedPoint _)) (hjs (τ ≫ w ≫ F) _)

variable (x) in
/-- Near a geometric point, the characters of the torsion over the point extend, compatibly with
their addition. -/
theorem exists_extend [IsFinite (torsionScheme E N).hom]
    [AlgebraicGeometry.Etale (torsionScheme E N).hom] :
    ∃ (V : S.Etale) (v : Over.mk x ⟶ (Etale.forget S).obj V)
      (g : torsionDual E N (Over.mk x) →+ torsionDual E N ((Etale.forget S).obj V)),
      (torsionDual.map E N v).comp g = AddMonoidHom.id _ := by
  obtain ⟨V, v, α, h₀, h₁, h₂⟩ := exists_torsion_partition x E N
  refine ⟨V, v, AddMonoidHom.mk' (fun h ↦ ⟨fun z ↦ h.1 (TorsionValues.torsionPoint (α z)),
    h₀.comp fun a ↦ h.1 (TorsionValues.torsionPoint a), fun U w p q r hr t ↦
      (congrArg (fun a ↦ h.1 (TorsionValues.torsionPoint a)) (h₂ U w p q r hr t).symm).trans
        (map_add (TorsionValues.eval h) (Additive.ofMul _) (Additive.ofMul _))⟩) fun _ _ ↦ rfl, ?_⟩
  ext h z
  obtain ⟨c, rfl⟩ := TorsionValues.torsionPoint_surjective z
  exact congrArg (fun a ↦ h.1 (TorsionValues.torsionPoint a)) (h₁ c)

end ComplementaryLemmas.TorsionStalk
