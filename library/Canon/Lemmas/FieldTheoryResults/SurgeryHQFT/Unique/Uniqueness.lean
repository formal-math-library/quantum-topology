/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Gluing

/-!
# Theories determined by related spanning vectors

The pairing of the space of an X-manifold with that of the reversed one by the elbow is
non-degenerate.  So a family of linear relations between the spaces of two theories that is
respected by X-homeomorphisms, cobordisms and disjoint unions, is the identity on empty
X-manifolds and is total on both sides consists of the graphs of an isomorphism of theories.

## Main results

* `FieldTheoryResults.HQFTUnique.eq_zero_of_capPairing`: non-degeneracy.
* `FieldTheoryResults.HQFTUnique.exists_hom_bijective_of_relation`: the isomorphism.
* `FieldTheoryResults.HQFTUnique.exists_hom_bijective_of_spanning`: theories with spanning vectors.
-/

open Set Topology HQFT
open scoped Manifold ContDiff TensorProduct

universe v w

noncomputable section

namespace FieldTheoryResults.HQFTUnique

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]
  (H : HQFT.{0} X x n K)

/-- An X-homeomorphism that moves no point acts as the identity. -/
theorem act_eq_refl {M : XManifold.{0} X x n} (e : M.XHomeomorph M)
    (he : ∀ m, e.toDiffeomorph m = m) (a : H.space M) : H.act e a = a := by
  have h := H.act_comp e e e fun m => by simp [he]
  exact ((H.act e).injective (LinearEquiv.congr_fun h a).symm)

/-- The action of an inverse. -/
theorem act_symm_apply {M N : XManifold.{0} X x n} (e : M.XHomeomorph N) (a : H.space N) :
    H.act e.symm a = (H.act e).symm a := by
  refine ((H.act e).eq_symm_apply).2 ?_
  have h := H.act_comp e.symm e (XManifold.XHomeomorph.refl N) fun m =>
    (e.toDiffeomorph.apply_symm_apply m).symm
  exact (LinearEquiv.congr_fun h a).symm.trans (act_eq_refl H _ (fun _ => rfl) a)

/-- The cylinder over an X-manifold acts as the identity. -/
theorem τ_cylinderCobordism (M : XManifold.{0} X x n) (a : H.space M) :
    H.τ M.cylinderCobordism a = a := by
  have h := LinearMap.congr_fun (H.τ_cylinder M.cylinderData) a
  refine Eq.trans ?_ (h.trans (act_eq_refl H (XManifold.XHomeomorph.refl M) (fun _ => rfl) a))
  exact congrArg (H.τ M.cylinderCobordism) 
    (act_eq_refl H (XManifold.XHomeomorph.refl M) (fun _ => rfl) a).symm

/-- A tensor joined to a vector, regrouped through an identification. -/
theorem assoc_rTensor_map {A B C L : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup L] [Module K L]
    (e : L ≃ₗ[K] A ⊗[K] B) (a : A) (c : B ⊗[K] C) :
    TensorProduct.assoc K A B C (e.rTensor C
      (TensorProduct.map (e.symm.toLinearMap ∘ₗ TensorProduct.mk K A B a) LinearMap.id c)) =
      a ⊗ₜ c := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul z m => simp
  | add c₁ c₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]

/-- A map that kills the first factor of a tensor kills it. -/
theorem map_map_eq_zero {A A' B C C' : Type*} [AddCommGroup A] [Module K A] [AddCommGroup A']
    [Module K A'] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup C']
    [Module K C'] {f : A →ₗ[K] A'} {L : B →ₗ[K] A} (h : f ∘ₗ L = 0) (g : C →ₗ[K] C')
    (c : B ⊗[K] C) : TensorProduct.map f g (TensorProduct.map L LinearMap.id c) = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul z m => simp [show f (L z) = 0 from LinearMap.congr_fun h z]
  | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]

/-- A vector joined to the unit of a one-dimensional piece. -/
theorem rid_map_unit {A E L : Type*} [AddCommGroup A] [Module K A] [AddCommGroup E] [Module K E]
    [AddCommGroup L] [Module K L] (D : L ≃ₗ[K] A ⊗[K] E) (e : E ≃ₗ[K] K) (a : A) :
    TensorProduct.rid K A (TensorProduct.map LinearMap.id e.toLinearMap
      (D (D.symm (a ⊗ₜ e.symm 1)))) = a := by
  simp

/-- **The elbow pairs the spaces of an X-manifold and of its reverse without degeneracy.** -/
theorem eq_zero_of_capPairing (M : XManifold.{0} X x n) (a : H.space M)
    (ha : ∀ z, H.τ (cap M.cylinderCobordism) ((H.tensorIso (capUnion M)).symm (a ⊗ₜ z)) = 0) :
    a = 0 := by
  let C := M.cylinderCobordism
  let U₀ := sumCobordismUnion C (cup C)
  let U₁ := sumCobordismUnion (cap C) C
  have hE : IsEmpty (cup C).xBase₀.M := inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x n).M)
  let o := (H.unitIso _ hE).symm 1
  let u := (H.tensorIso U₀.base₀).symm (a ⊗ₜ o)
  -- the image in the middle
  have hmid : H.tensorIso U₀.base₁ (H.τ (zigzag₀ M) u) = a ⊗ₜ H.τ (cup C) o := by
    refine (LinearMap.congr_fun (H.τ_disjointUnion U₀) u).trans ?_
    show TensorProduct.map (H.τ C) (H.τ (cup C))
      (H.tensorIso U₀.base₀ ((H.tensorIso U₀.base₀).symm (a ⊗ₜ o))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (· ⊗ₜ[K] H.τ (cup C) o) (τ_cylinderCobordism H M a)
  -- the regrouping
  let w := H.act (zigzagMiddle M) (H.τ (zigzag₀ M) u)
  let c := H.tensorIso (cupUnion M) (H.τ (cup C) o)
  have hnat : H.tensorIso (transportUnion U₀.base₁ (zigzagMiddle M)) w = a ⊗ₜ H.τ (cup C) o := by
    refine (LinearMap.congr_fun (H.tensorIso_natural U₀.base₁
      (transportUnion U₀.base₁ (zigzagMiddle M)) (XManifold.XHomeomorph.refl _)
      (XManifold.XHomeomorph.refl _)
      (zigzagMiddle M) (fun _ => rfl) fun _ => rfl) (H.τ (zigzag₀ M) u)).trans ?_
    show TensorProduct.map _ _ (H.tensorIso U₀.base₁ (H.τ (zigzag₀ M) u)) = _
    rw [hmid]
    exact (TensorProduct.map_tmul _ _ _ _).trans
      (congrArg₂ (· ⊗ₜ[K] ·) (act_eq_refl H _ (fun _ => rfl) _)
        (act_eq_refl H _ (fun _ => rfl) _))
  let L : H.space (reverseManifold M) →ₗ[K] H.space (cap C).xBase₀ :=
    (H.tensorIso (capUnion M)).symm.toLinearMap ∘ₗ TensorProduct.mk K _ _ a
  have hassoc : H.tensorIso U₁.base₀ w = TensorProduct.map L LinearMap.id c := by
    apply ((H.tensorIso (capUnion M)).rTensor (H.space C.xBase₀)).injective
    apply (TensorProduct.assoc K (H.space M) (H.space (reverseManifold M)) (H.space M)).injective
    have h := LinearMap.congr_fun (H.tensorIso_assoc (capUnion M) U₁.base₀ (cupUnion M)
      (transportUnion U₀.base₁ (zigzagMiddle M)) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) w
    refine h.trans ?_
    show TensorProduct.map LinearMap.id (H.tensorIso (cupUnion M)).toLinearMap
      (H.tensorIso (transportUnion U₀.base₁ (zigzagMiddle M)) w) = _
    rw [hnat]
    exact (assoc_rTensor_map (H.tensorIso (capUnion M)) a c).symm
  -- the second piece kills the image
  have htop : H.τ (zigzag₁ M) w = 0 := by
    apply (H.tensorIso U₁.base₁).injective
    refine (LinearMap.congr_fun (H.τ_disjointUnion U₁) w).trans ?_
    show TensorProduct.map (H.τ (cap C)) (H.τ C) (H.tensorIso U₁.base₀ w) = _
    rw [hassoc]
    exact (map_map_eq_zero (f := H.τ (cap C)) (L := L) (LinearMap.ext ha) (H.τ C) c).trans
      (map_zero _).symm
  -- the gluing
  have hglue := LinearMap.congr_fun (H.τ_gluing (zigzagMiddle M) (zigzag M)) u
  have hbot : H.act (zigzagBot M) u = a := by
    have h := LinearMap.congr_fun (H.tensorIso_unit_right U₀.base₀ hE (zigzagBot M).symm
      fun m => rfl) u
    have h' : H.act (zigzagBot M).symm a = u := by
      refine ((H.act (zigzagBot M).symm).eq_symm_apply).1 ?_
      refine Eq.trans ?_ h
      exact (rid_map_unit (H.tensorIso U₀.base₀) (H.unitIso _ hE) a).symm
    rw [← h']
    exact (congrArg (H.act (zigzagBot M)) (act_symm_apply H (zigzagBot M) a)).trans
      ((H.act (zigzagBot M)).apply_symm_apply a)
  refine (τ_cylinderCobordism H M a).symm.trans ?_
  refine (congrArg (H.τ C) hbot.symm).trans (hglue.trans ?_)
  show H.act (zigzagTop M) (H.τ (zigzag₁ M) w) = 0
  rw [htop]
  exact map_zero _

variable {H}

/-- **Relations that are natural and total are the graphs of an isomorphism of theories.** -/
theorem exists_hom_bijective_of_relation {H' : HQFT.{0} X x n K}
    (R : ∀ M, Submodule K (H.space M × H'.space M))
    (hact : ∀ {M N : XManifold.{0} X x n} (f : M.XHomeomorph N) a b,
      (a, b) ∈ R M → (H.act f a, H'.act f b) ∈ R N)
    (hτ : ∀ (W : XCobordism.{0} X x n) a b, (a, b) ∈ R W.xBase₀ →
      (H.τ W a, H'.τ W b) ∈ R W.xBase₁)
    (htensor : ∀ {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) a b c d,
      (a, b) ∈ R M → (c, d) ∈ R N →
      ((H.tensorIso D).symm (a ⊗ₜ c), (H'.tensorIso D).symm (b ⊗ₜ d)) ∈ R L)
    (hunit : ∀ (M : XManifold.{0} X x n) (h : IsEmpty M.M) a b, (a, b) ∈ R M →
      H.unitIso M h a = H'.unitIso M h b)
    (hfst : ∀ M a, ∃ b, (a, b) ∈ R M) (hsnd : ∀ M b, ∃ a, (a, b) ∈ R M) :
    ∃ f : HQFT.Hom H H', (∀ M, Function.Bijective (f.app M)) ∧
      ∀ M a b, (a, b) ∈ R M → f.app M a = b := by
  have hker₂ : ∀ M b, (0, b) ∈ R M → b = 0 := by
    intro M b hb
    refine eq_zero_of_capPairing H' M b fun z => ?_
    obtain ⟨z', hz⟩ := hsnd _ z
    have h := hτ (cap M.cylinderCobordism) _ _ (htensor (capUnion M) _ _ _ _ hb hz)
    have he : IsEmpty (cap M.cylinderCobordism).xBase₁.M :=
      inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x n).M)
    have h' := hunit _ he _ _ h
    simp only [TensorProduct.zero_tmul, map_zero] at h'
    exact (H'.unitIso _ he).map_eq_zero_iff.1 h'.symm
  have hker₁ : ∀ M a, (a, 0) ∈ R M → a = 0 := by
    intro M a ha
    refine eq_zero_of_capPairing H M a fun z => ?_
    obtain ⟨z', hz⟩ := hfst _ z
    have h := hτ (cap M.cylinderCobordism) _ _ (htensor (capUnion M) _ _ _ _ ha hz)
    have he : IsEmpty (cap M.cylinderCobordism).xBase₁.M :=
      inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x n).M)
    have h' := hunit _ he _ _ h
    simp only [TensorProduct.zero_tmul, map_zero] at h'
    exact (H.unitIso _ he).map_eq_zero_iff.1 h'
  choose g hg using hfst
  have huniq : ∀ M a b, (a, b) ∈ R M → g M a = b := fun M a b h => by
    refine sub_eq_zero.1 (hker₂ M _ ?_)
    simpa using (R M).sub_mem (hg M a) h
  let app : ∀ M, H.space M →ₗ[K] H'.space M := fun M =>
    { toFun := g M
      map_add' := fun a b => huniq M _ _ ((R M).add_mem (hg M a) (hg M b))
      map_smul' := fun r a => huniq M _ _ ((R M).smul_mem r (hg M a)) }
  refine ⟨{ app := app, app_act := ?_, app_tensor := ?_, app_unit := ?_, app_τ := ?_ },
    fun M => ⟨fun a b h => sub_eq_zero.1 (hker₁ M _ ?_), fun b => ?_⟩, huniq⟩
  · intro M N f
    exact LinearMap.ext fun a => huniq N _ _ (hact f _ _ (hg M a))
  · intro M N L D
    refine LinearMap.ext fun l => ?_
    obtain ⟨t, rfl⟩ := (H.tensorIso D).symm.surjective l
    show H'.tensorIso D (app L ((H.tensorIso D).symm t)) =
      TensorProduct.map (app M) (app N) (H.tensorIso D ((H.tensorIso D).symm t))
    rw [LinearEquiv.apply_symm_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [show app L ((H.tensorIso D).symm (a ⊗ₜ c)) = _ from
        huniq L _ _ (htensor D _ _ _ _ (hg M a) (hg N c)), LinearEquiv.apply_symm_apply]
      rfl
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro M h
    exact LinearMap.ext fun a => (hunit M h _ _ (hg M a)).symm
  · intro W
    exact LinearMap.ext fun a => huniq _ _ _ (hτ W _ _ (hg _ a))
  · have h' : g M a = g M b := h
    simpa [h'] using (R M).sub_mem (hg M a) (hg M b)
  · obtain ⟨a, ha⟩ := hsnd M b
    exact ⟨a, huniq M a b ha⟩

/-- The relation spanned by two families of vectors carried along X-homeomorphisms. -/
def vectorRelation {H' : HQFT.{0} X x n K} {ι : Type*} (s : ι → XManifold.{0} X x n)
    (a : ∀ i, H.space (s i)) (b : ∀ i, H'.space (s i)) (M : XManifold.{0} X x n) :
    Submodule K (H.space M × H'.space M) :=
  Submodule.span K {y | ∃ (i : ι) (e : (s i).XHomeomorph M), y = (H.act e (a i), H'.act e (b i))}

/-- **Theories with spanning vectors that correspond are isomorphic**: the vectors carried along
X-homeomorphisms span every space in both theories, cobordisms and disjoint unions send them to
corresponding combinations, and on empty X-manifolds they agree. -/
theorem exists_hom_bijective_of_spanning {H' : HQFT.{0} X x n K} {ι : Type*}
    (s : ι → XManifold.{0} X x n) (a : ∀ i, H.space (s i)) (b : ∀ i, H'.space (s i))
    (ha : ∀ M, Submodule.span K
      {y | ∃ (i : ι) (e : (s i).XHomeomorph M), y = H.act e (a i)} = ⊤)
    (hb : ∀ M, Submodule.span K
      {y | ∃ (i : ι) (e : (s i).XHomeomorph M), y = H'.act e (b i)} = ⊤)
    (hτ : ∀ (W : XCobordism.{0} X x n) (i : ι) (e : (s i).XHomeomorph W.xBase₀),
      (H.τ W (H.act e (a i)), H'.τ W (H'.act e (b i))) ∈ vectorRelation s a b W.xBase₁)
    (htensor : ∀ {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) (i j : ι)
      (e : (s i).XHomeomorph M) (e' : (s j).XHomeomorph N),
      ((H.tensorIso D).symm (H.act e (a i) ⊗ₜ H.act e' (a j)),
        (H'.tensorIso D).symm (H'.act e (b i) ⊗ₜ H'.act e' (b j))) ∈ vectorRelation s a b L)
    (hunit : ∀ (M : XManifold.{0} X x n) (h : IsEmpty M.M) (i : ι) (e : (s i).XHomeomorph M),
      H.unitIso M h (H.act e (a i)) = H'.unitIso M h (H'.act e (b i))) :
    ∃ f : HQFT.Hom H H', (∀ M, Function.Bijective (f.app M)) ∧
      ∀ i, f.app (s i) (a i) = b i := by
  let R := vectorRelation s a b
  have hact : ∀ {M N : XManifold.{0} X x n} (f : M.XHomeomorph N) y z,
      (y, z) ∈ R M → (H.act f y, H'.act f z) ∈ R N := by
    intro M N f y z h
    have hle : R M ≤ (R N).comap ((H.act f).toLinearMap.prodMap (H'.act f).toLinearMap) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, e, rfl⟩
      exact Submodule.subset_span ⟨i, e.trans f, Prod.ext
        (LinearEquiv.congr_fun (H.act_comp e f (e.trans f) fun _ => rfl) (a i)).symm
        (LinearEquiv.congr_fun (H'.act_comp e f (e.trans f) fun _ => rfl) (b i)).symm⟩
    exact hle h
  have hτ' : ∀ (W : XCobordism.{0} X x n) y z, (y, z) ∈ R W.xBase₀ →
      (H.τ W y, H'.τ W z) ∈ R W.xBase₁ := by
    intro W y z h
    have hle : R W.xBase₀ ≤ (R W.xBase₁).comap ((H.τ W).prodMap (H'.τ W)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, e, rfl⟩
      exact hτ W i e
    exact hle h
  have ht : ∀ {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) y z y' z',
      (y, z) ∈ R M → (y', z') ∈ R N →
      ((H.tensorIso D).symm (y ⊗ₜ y'), (H'.tensorIso D).symm (z ⊗ₜ z')) ∈ R L := by
    intro M N L D
    let β : (H.space M × H'.space M) →ₗ[K] (H.space N × H'.space N) →ₗ[K]
        (H.space L × H'.space L) :=
      LinearMap.mk₂ K (fun p q => ((H.tensorIso D).symm (p.1 ⊗ₜ q.1),
          (H'.tensorIso D).symm (p.2 ⊗ₜ q.2)))
        (fun p p' q => by simp [TensorProduct.add_tmul])
        (fun r p q => Prod.ext (by simp [← TensorProduct.smul_tmul'])
          (by simp [← TensorProduct.smul_tmul']))
        (fun p q q' => by simp [TensorProduct.tmul_add])
        (fun r p q => by simp [TensorProduct.tmul_smul])
    have hle : Submodule.map₂ β (R M) (R N) ≤ R L := by
      rw [show R M = Submodule.span K _ from rfl, show R N = Submodule.span K _ from rfl,
        Submodule.map₂_span_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, e, rfl⟩, _, ⟨j, e', rfl⟩, rfl⟩
      exact htensor D i j e e'
    exact fun y z y' z' h h' => hle (Submodule.apply_mem_map₂ β h h')
  have hu : ∀ (M : XManifold.{0} X x n) (h : IsEmpty M.M) y z, (y, z) ∈ R M →
      H.unitIso M h y = H'.unitIso M h z := by
    intro M h y z hyz
    have hle : R M ≤ LinearMap.eqLocus ((H.unitIso M h).toLinearMap ∘ₗ LinearMap.fst K _ _)
        ((H'.unitIso M h).toLinearMap ∘ₗ LinearMap.snd K _ _) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, e, rfl⟩
      exact hunit M h i e
    exact hle hyz
  have hfst : ∀ M y, ∃ z, (y, z) ∈ R M := by
    intro M y
    have hle : (⊤ : Submodule K (H.space M)) ≤ (R M).map (LinearMap.fst K _ _) := by
      rw [← ha M, Submodule.span_le]
      rintro _ ⟨i, e, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨i, e, rfl⟩, rfl⟩
    obtain ⟨⟨y', z⟩, hz, rfl⟩ := hle (Submodule.mem_top (x := y))
    exact ⟨z, hz⟩
  have hsnd : ∀ M z, ∃ y, (y, z) ∈ R M := by
    intro M z
    have hle : (⊤ : Submodule K (H'.space M)) ≤ (R M).map (LinearMap.snd K _ _) := by
      rw [← hb M, Submodule.span_le]
      rintro _ ⟨i, e, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨i, e, rfl⟩, rfl⟩
    obtain ⟨⟨y, z'⟩, hy, rfl⟩ := hle (Submodule.mem_top (x := z))
    exact ⟨y, hy⟩
  obtain ⟨f, hf, hR⟩ := exists_hom_bijective_of_relation R hact hτ' ht hu hfst hsnd
  refine ⟨f, hf, fun i => hR _ _ _ (Submodule.subset_span ⟨i, XManifold.XHomeomorph.refl _, ?_⟩)⟩
  exact Prod.ext (act_eq_refl H _ (fun _ => rfl) _).symm (act_eq_refl H' _ (fun _ => rfl) _).symm

end FieldTheoryResults.HQFTUnique

end
