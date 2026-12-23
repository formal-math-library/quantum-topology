import Canon.HomologyTheories.Proofs.Model.FamilyHom
import Canon.Lemmas.Disproofs.FactorizationHomology.InfinityTheory

/-!
# The collapse of a morphism of families of manifolds

A morphism of finite families of manifolds embeds a part of the disjoint union of the first family
in that of the second.  Its collapse goes the other way between the one-point compactifications.
The collapses of a path of morphisms form a homotopy: by invariance of domain the images of an
open set along the path form an open set.

## Main definitions and results

* `Disproofs.familyCollapse f`: the collapse of the morphism `f`.
* `Disproofs.familyCollapse_comp`: the collapse of a composite.
* `Disproofs.isOpenMap_track`: the track of a homotopy of injections between finitary
  manifolds of one dimension is open.
* `Disproofs.continuous_familyCollapse_path`: the collapses of a path of morphisms.
-/

open Set Topology unitInterval FactorizationHomology CategoryTheory
open scoped OnePoint
open FactorizationHomology.MfldOp.Fam (memberMap)

namespace Disproofs

/-- A map to a one-point compactification, defined on the product of a compactification with a
space of parameters and keeping infinity, is continuous as soon as the finite points that it sends
to an open set form an open set and those that it sends to a compact set form a compact set. -/
theorem continuous_of_isOpen_of_isCompact {M U T : Type*} [TopologicalSpace M]
    [TopologicalSpace U] [TopologicalSpace T] [WeaklyLocallyCompactSpace M] [T2Space M]
    [T2Space T] {C : OnePoint M × T → OnePoint U} (hinf : ∀ t, C (∞, t) = ∞)
    (ho : ∀ W : Set U, IsOpen W → IsOpen {p : M × T | ∃ u ∈ W, C (p.1, p.2) = u})
    (hk : ∀ K : Set U, IsCompact K → IsCompact {p : M × T | ∃ u ∈ K, C (p.1, p.2) = u}) :
    Continuous C := by
  have hi : IsOpenEmbedding (Prod.map ((↑) : M → OnePoint M) (id : T → T)) :=
    OnePoint.isOpenEmbedding_coe.prodMap .id
  -- the preimage of a set of finite points
  have key : ∀ W : Set U, C ⁻¹' ((↑) '' W) =
      Prod.map ((↑) : M → OnePoint M) id '' {p : M × T | ∃ u ∈ W, C (p.1, p.2) = u} := by
    intro W
    ext ⟨x, t⟩
    constructor
    · rintro ⟨u, hu, he⟩
      have hx : x ≠ ∞ := fun h => by
        rw [h, hinf] at he
        exact OnePoint.coe_ne_infty u he
      obtain ⟨m, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
      exact ⟨(m, t), ⟨u, hu, he.symm⟩, rfl⟩
    · rintro ⟨⟨m, t'⟩, ⟨u, hu, he⟩, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨u, hu, he.symm⟩
  refine continuous_def.2 fun s hs => ?_
  by_cases h : ∞ ∈ s
  · have hK := ((OnePoint.isOpen_iff_of_mem h).1 hs).2
    have hs' : sᶜ = (↑) '' ((↑) ⁻¹' s : Set U)ᶜ := by
      rw [← preimage_compl, image_preimage_eq_inter_range, left_eq_inter]
      intro x hx
      exact OnePoint.ne_infty_iff_exists.1 fun h' => hx (h' ▸ h)
    rw [← isClosed_compl_iff, ← preimage_compl, hs', key]
    exact ((hk _ hK).image hi.continuous).isClosed
  · have hs' : s = (↑) '' ((↑) ⁻¹' s : Set U) := by
      rw [image_preimage_eq_inter_range, left_eq_inter]
      intro x hx
      exact OnePoint.ne_infty_iff_exists.1 fun h' => h (h' ▸ hx)
    rw [hs', key]
    exact hi.isOpenMap _ (ho _ ((OnePoint.isOpen_iff_of_notMem h).1 hs))

/-- The product of a finitary manifold with the line is locally Euclidean. -/
theorem exists_openPartialHomeomorph_prod_real {n : ℕ} {X : Type*} [TopologicalSpace X]
    (hX : IsFinitaryManifold n X) (p : X × ℝ) :
    ∃ φ : OpenPartialHomeomorph (X × ℝ) (EuclideanSpace ℝ (Fin n) × ℝ), p ∈ φ.source := by
  obtain ⟨φ, hφ⟩ := HomologyTheories.exists_openPartialHomeomorph hX p.1
  exact ⟨φ.prod (OpenPartialHomeomorph.refl ℝ), hφ, mem_univ _⟩

/-- The track `(x, t) ↦ (H (x, t), t)` of a homotopy `H` of injections between finitary manifolds
of one dimension is open, by invariance of domain. -/
theorem isOpenMap_track {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsFinitaryManifold n M) (hN : IsFinitaryManifold n N) {H : M × I → N}
    (hH : Continuous H) (hinj : ∀ t, Function.Injective fun x => H (x, t)) :
    IsOpenMap fun p : M × I => (H p, p.2) := by
  let r : ℝ → I := projIcc 0 1 zero_le_one
  let g : M × ℝ → N × ℝ := fun p => (H (p.1, r p.2), p.2)
  have hg : Continuous g :=
    (hH.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).prodMk
      continuous_snd
  have hgi : Function.Injective g := by
    rintro ⟨x, s⟩ ⟨x', s'⟩ h
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (hinj _ h₁) rfl
  have hopen : IsOpenMap g := Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id
    Function.injective_id (exists_openPartialHomeomorph_prod_real hM)
    (exists_openPartialHomeomorph_prod_real hN) hg hgi
  intro W hW
  have hW' : IsOpen {p : M × ℝ | (p.1, r p.2) ∈ W} :=
    hW.preimage (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have he : (fun p : M × I => (H p, p.2)) '' W =
      (fun q : N × I => (q.1, (q.2 : ℝ))) ⁻¹' (g '' {p : M × ℝ | (p.1, r p.2) ∈ W}) := by
    ext ⟨y, t⟩
    constructor
    · rintro ⟨⟨x, t'⟩, hx, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have ht : r (t' : ℝ) = t' := projIcc_val zero_le_one t'
      exact ⟨(x, t'), by simpa only [mem_ofPred_eq, ht] using hx, by simp only [g, ht]⟩
    · rintro ⟨⟨x, s⟩, hx, he⟩
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      have ht : r s = t := by
        rw [show s = (t : ℝ) from h₂]
        exact projIcc_val zero_le_one t
      simp only [mem_ofPred_eq, ht] at hx h₁
      exact ⟨(x, t), hx, Prod.ext h₁ rfl⟩
  rw [he]
  exact (hopen _ hW').preimage (by fun_prop)

section Family

variable {n : ℕ} {X Y Z : MfldOp.Fam.{0} n}

open Classical in
/-- The *collapse* of a morphism of families of manifolds: the map between the one-point
compactifications of the disjoint unions, in the other direction, that sends the image of a point
that the morphism keeps to this point and every other point to infinity. -/
noncomputable def familyCollapse (f : X ⟶ Y) (p : OnePoint Y.total) : OnePoint X.total :=
  if h : ∃ (x : X.total) (y : Y.total), p = y ∧ f.1.2 (Sum.inl x) = Sum.inl y then
    (h.choose : OnePoint X.total) else ∞

/-- The collapse of a morphism of families sends infinity to infinity. -/
@[simp]
theorem familyCollapse_infty (f : X ⟶ Y) : familyCollapse f ∞ = ∞ :=
  dif_neg fun ⟨_, _, h, _⟩ => OnePoint.infty_ne_coe _ h

/-- The collapse of a morphism of families sends a finite point to a finite point exactly when the
morphism sends the second to the first. -/
theorem familyCollapse_eq_coe_iff (f : X ⟶ Y) {y : Y.total} {x : X.total} :
    familyCollapse f y = x ↔ f.1.2 (Sum.inl x) = Sum.inl y := by
  constructor
  · intro h
    by_cases hy : ∃ (x : X.total) (y' : Y.total), (y : OnePoint Y.total) = y' ∧
        f.1.2 (Sum.inl x) = Sum.inl y'
    · rw [familyCollapse, dif_pos hy, OnePoint.coe_eq_coe] at h
      obtain ⟨y', hy', hx⟩ := hy.choose_spec
      rw [← h, hx, OnePoint.coe_injective hy']
    · rw [familyCollapse, dif_neg hy] at h
      exact absurd h.symm (OnePoint.coe_ne_infty x)
  · intro h
    have hy : ∃ (x : X.total) (y' : Y.total), (y : OnePoint Y.total) = y' ∧
        f.1.2 (Sum.inl x) = Sum.inl y' := ⟨x, y, rfl, h⟩
    rw [familyCollapse, dif_pos hy]
    obtain ⟨y', hy', hx⟩ := hy.choose_spec
    rw [← OnePoint.coe_injective hy'] at hx
    exact congrArg _ (Sum.inl_injective (MfldOp.Fam.hom_injOn f ⟨_, hx.symm⟩ ⟨_, h.symm⟩
      (hx.trans h.symm)))

/-- The collapse of the identity is the identity. -/
theorem familyCollapse_id (X : MfldOp.Fam.{0} n) : familyCollapse (𝟙 X) = id :=
  onePoint_ext (familyCollapse_infty _) rfl fun x x' => by
    rw [familyCollapse_eq_coe_iff, id, OnePoint.coe_eq_coe]
    exact ⟨fun h => (Sum.inl_injective h).symm, fun h => congrArg Sum.inl h.symm⟩

/-- The collapse of a composite is the composite of the collapses in the other order. -/
theorem familyCollapse_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    familyCollapse (f ≫ g) = familyCollapse f ∘ familyCollapse g := by
  refine onePoint_ext (familyCollapse_infty _) (by simp) fun z x => ?_
  rw [familyCollapse_eq_coe_iff]
  change g.1.2 (f.1.2 (Sum.inl x)) = Sum.inl z ↔ familyCollapse f (familyCollapse g z) = x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := MfldOp.Fam.preimage_range_inl_subset g ⟨z, h.symm⟩
    rw [← hy] at h
    rw [(familyCollapse_eq_coe_iff g).2 h, (familyCollapse_eq_coe_iff f).2 hy.symm]
  · intro h
    have hz : familyCollapse g z ≠ ∞ := fun h' => by
      rw [h', familyCollapse_infty] at h
      exact OnePoint.infty_ne_coe x h
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hz
    rw [← hy, familyCollapse_eq_coe_iff] at h
    rw [h, (familyCollapse_eq_coe_iff g).1 hy.symm]

/-- The disjoint union of a family of manifolds is Hausdorff. -/
theorem t2Space_total (X : MfldOp.Fam.{0} n) : T2Space X.total :=
  have : ∀ i, T2Space (X.2 i) := fun i => (X.2 i).2.1
  inferInstance

/-- The disjoint union of a family of manifolds is locally compact. -/
theorem locallyCompactSpace_total (X : MfldOp.Fam.{0} n) : LocallyCompactSpace X.total :=
  have := MfldOp.Fam.locallyCompactSpace_pointed X
  IsOpenEmbedding.inl.locallyCompactSpace (X := X.total) (Y := X.pointed)

variable {F : I → (X ⟶ Y)} (hF : Continuous F)
include hF

/-- Along a path of morphisms of families the images of an open set form an open set. -/
theorem isOpen_setOf_map_eq {W : Set X.total} (hW : IsOpen W) :
    IsOpen {p : Y.total × I | ∃ x ∈ W, (F p.2).1.2 (Sum.inl x) = Sum.inl p.1} := by
  have hα : ∀ t, (F t).1.1 = (F 0).1.1 := fun t =>
    ((MfldOp.Fam.isLocallyConstant_hom_index X Y).comp_continuous hF).apply_eq_of_preconnectedSpace
      t 0
  choose g hg using fun (i : Fin X.1) (j : Fin Y.1) (h : (F 0).1.1 i = some j) (t : I) =>
    MfldOp.Fam.exists_emb_of_index_eq_some (F t) ((congrFun (hα t) i).trans h)
  have key : {p : Y.total × I | ∃ x ∈ W, (F p.2).1.2 (Sum.inl x) = Sum.inl p.1} =
      ⋃ (i) (j) (h : (F 0).1.1 i = some j), (fun q : Y.2 j × I => ((⟨j, q.1⟩ : Y.total), q.2)) ''
        ((fun p : X.2 i × I => (g i j h p.2 p.1, p.2)) '' {p | (⟨i, p.1⟩ : X.total) ∈ W}) := by
    ext ⟨y, t⟩
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨i, x⟩, hx, he⟩
      cases h : (F 0).1.1 i with
      | none =>
        have h' := MfldOp.Fam.hom_apply_of_index_eq_none (F t) ((congrFun (hα t) i).trans h) x
        exact absurd (he.symm.trans h') Sum.inl_ne_inr
      | some j =>
        refine ⟨i, j, h, _, ⟨(x, t), hx, rfl⟩, Prod.ext ?_ rfl⟩
        exact Sum.inl_injective ((hg i j h t x).symm.trans he)
    · rintro ⟨i, j, h, _, ⟨⟨x, t'⟩, hx, rfl⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨_, hx, hg i j h t' x⟩
  rw [key]
  refine isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun h => ?_
  have hc : Continuous fun t => (g i j h t).1 :=
    HomologyTheories.continuous_member hF fun t x => hg i j h t x
  have : LocallyCompactSpace (X.2 i) := (X.2 i).2.locallyCompactSpace
  have hH : Continuous fun p : X.2 i × I => g i j h p.2 p.1 :=
    continuous_eval.comp ((hc.comp continuous_snd).prodMk continuous_fst)
  have h₁ := isOpenMap_track (X.2 i).2 (Y.2 j).2 hH fun t => (g i j h t).2.injective
  have h₂ : IsOpenMap fun y : Y.2 j => (⟨j, y⟩ : Y.total) :=
    @isOpenMap_sigmaMk (Fin Y.1) (fun i => (Y.2 i : Type)) _ j
  exact (h₂.prodMap .id) _ (h₁ _ (hW.preimage (continuous_sigmaMk.comp continuous_fst)))

/-- Along a path of morphisms of families the images of a compact set form a compact set. -/
theorem isCompact_setOf_map_eq {K : Set X.total} (hK : IsCompact K) :
    IsCompact {p : Y.total × I | ∃ x ∈ K, (F p.2).1.2 (Sum.inl x) = Sum.inl p.1} := by
  have : LocallyCompactSpace X.pointed := MfldOp.Fam.locallyCompactSpace_pointed X
  let Φ : X.total × I → Y.pointed × I := fun p => ((F p.2).1.2 (Sum.inl p.1), p.2)
  have hΦ : Continuous Φ :=
    (continuous_eval.comp ((((MfldOp.Fam.continuous_hom_map X Y).comp hF).comp
      continuous_snd).prodMk (continuous_inl.comp continuous_fst))).prodMk continuous_snd
  have he : {p : Y.total × I | ∃ x ∈ K, (F p.2).1.2 (Sum.inl x) = Sum.inl p.1} =
      Prod.map (Sum.inl : Y.total → Y.pointed) id ⁻¹' (Φ '' (K ×ˢ univ)) := by
    ext ⟨y, t⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x, t), ⟨hx, mem_univ _⟩, Prod.ext hxy rfl⟩
    · rintro ⟨⟨x, t'⟩, hx, hxy⟩
      obtain ⟨h, rfl⟩ := Prod.mk.inj hxy
      exact ⟨x, hx.1, h⟩
  rw [he]
  exact (IsClosedEmbedding.inl.prodMap .id).isCompact_preimage
    ((hK.prod isCompact_univ).image hΦ)

/-- The collapses of a path of morphisms of families are a homotopy. -/
theorem continuous_familyCollapse_path :
    Continuous fun p : OnePoint Y.total × I => familyCollapse (F p.2) p.1 := by
  have := t2Space_total Y
  have := locallyCompactSpace_total Y
  refine continuous_of_isOpen_of_isCompact (fun t => familyCollapse_infty _) (fun W hW => ?_)
    fun K hK => ?_
  · simpa only [familyCollapse_eq_coe_iff] using isOpen_setOf_map_eq hF hW
  · simpa only [familyCollapse_eq_coe_iff] using isCompact_setOf_map_eq hF hK

omit hF in
/-- The collapse of a morphism of families is continuous. -/
theorem continuous_familyCollapse (f : X ⟶ Y) : Continuous (familyCollapse f) :=
  (continuous_familyCollapse_path (F := fun _ => f) continuous_const).comp
    (continuous_id.prodMk (continuous_const (y := (0 : I))))

end Family

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
