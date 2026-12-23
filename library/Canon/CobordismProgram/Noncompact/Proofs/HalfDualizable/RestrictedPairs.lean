import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.Lemmas.SimplicialPresheaf.DiscreteDelta
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core

/-!
# Pairs of a theory and a cap over some of the left halves

For a target without duals not every left half has a cap whose right side is a right half.  The
pairs of a theory and a chosen cap are then the left halves in the components which have one.

## Main results

* `CobordismProgram.Noncompact.π₀_mk_eq_of_split`: over one component of left halves the right
  sides of the caps lie in one component.
* `CobordismProgram.Noncompact.exists_isWeakEquivalence_capPairs_split`: the comparison.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)
open CobordismLow CobordismLow.Local

universe u

namespace CobordismProgram.Noncompact

variable {B S MU MV MW ML ME M₀ : SSet.{u}}

/-- **Right sides over one component.**  Two caps over two left halves in one component have
right sides in one component. -/
theorem π₀_mk_eq_of_split [SSet.KanComplex ML] {u : MU ⟶ MW} {l : MU ⟶ ML}
    {a : ML ⟶ M₀} {e : ME ⟶ M₀} {w : MW ⟶ M₀} (hl : l ≫ a = u ≫ w)
    {pL : S ⟶ ML} {pR : S ⟶ ME} [Fibration e] (sides : IsPullback pL pR a e) (p : B ⟶ S)
    [Fibration p] (U : Set (SSet.π₀ B)) {A₀ : Set (SSet.π₀ ML)}
    (hUA : ∀ b, SSet.π₀.mk b ∈ U → SSet.π₀.mk ((p ≫ pL).app (op ⦋0⦌) b) ∈ A₀)
    (hA : Canon.IsWeakEquivalence (componentsLift A₀ ((componentsSubcomplex B U).ι ≫ p ≫ pL)
      fun z ↦ hUA _ (Canon.π₀_mk_mem_of_componentsSubcomplex U z)))
    {x x' : MU _⦋0⦌} {b b' : B _⦋0⦌} {z z' : (pullback w e : SSet.{u}) _⦋0⦌}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hb : SSet.π₀.mk b ∈ U) (hb' : SSet.π₀.mk b' ∈ U)
    (hbx : (p ≫ pL).app (op ⦋0⦌) b = l.app (op ⦋0⦌) x)
    (hbx' : (p ≫ pL).app (op ⦋0⦌) b' = l.app (op ⦋0⦌) x')
    (hz₁ : (pullback.fst w e).app (op ⦋0⦌) z = u.app (op ⦋0⦌) x)
    (hz₂ : (pullback.snd w e).app (op ⦋0⦌) z = (p ≫ pR).app (op ⦋0⦌) b)
    (hz₁' : (pullback.fst w e).app (op ⦋0⦌) z' = u.app (op ⦋0⦌) x')
    (hz₂' : (pullback.snd w e).app (op ⦋0⦌) z' = (p ≫ pR).app (op ⦋0⦌) b') :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  let i := (componentsSubcomplex B U).ι
  let q := i ≫ p ≫ pL
  let PA : Set (SSet.π₀ MU) := SSet.mapπ₀ l ⁻¹' A₀
  let j := (componentsSubcomplex MU PA).ι
  have : Fibration i := Canon.fibration_componentsSubcomplex_ι B U
  have : Fibration j := Canon.fibration_componentsSubcomplex_ι MU PA
  have : Fibration pL := HigherCat.fibration_of_isPullback sides.flip
  have hlA : ∀ y, SSet.π₀.mk ((j ≫ l).app (op ⦋0⦌) y) ∈ A₀ := fun y ↦ by
    have h := Canon.π₀_mk_mem_of_componentsSubcomplex PA y
    rwa [Set.mem_preimage, SSet.mapπ₀_mk] at h
  have hAU : Canon.IsWeakEquivalence (pullback.fst (j ≫ l) q) :=
    isWeakEquivalence_pullback_fst_of_componentsLift (j ≫ l) q hlA _ hA
  have hwA : (pullback.fst (j ≫ l) q ≫ j ≫ u) ≫ w =
      (pullback.snd (j ≫ l) q ≫ i ≫ p ≫ pR) ≫ e := by
    simp only [Category.assoc]
    rw [← hl, ← sides.w]
    simpa only [q, Category.assoc] using pullback.condition (f := j ≫ l) (g := q) =≫ a
  let θ := pullback.lift _ _ hwA
  have point : ∀ {x : MU _⦋0⦌} {b : B _⦋0⦌} {z : (pullback w e : SSet.{u}) _⦋0⦌},
      SSet.π₀.mk b ∈ U → (p ≫ pL).app (op ⦋0⦌) b = l.app (op ⦋0⦌) x →
      (pullback.fst w e).app (op ⦋0⦌) z = u.app (op ⦋0⦌) x →
      (pullback.snd w e).app (op ⦋0⦌) z = (p ≫ pR).app (op ⦋0⦌) b →
      ∃ t : (pullback (j ≫ l) q : SSet.{u}) _⦋0⦌,
        j.app (op ⦋0⦌) ((pullback.fst (j ≫ l) q).app (op ⦋0⦌) t) = x ∧
          θ.app (op ⦋0⦌) t = z := by
    intro x b z hb hbx h₁ h₂
    have hxA : SSet.π₀.mk x ∈ PA := by
      rw [Set.mem_preimage, SSet.mapπ₀_mk, ← hbx]
      exact hUA b hb
    let x₀ : (componentsSubcomplex MU PA : SSet.{u}) _⦋0⦌ :=
      ⟨x, fun v ↦ by rwa [Subsingleton.elim (SimplexCategory.const ⦋0⦌ (op ⦋0⦌).unop v) (𝟙 _),
        op_id, Functor.map_id_apply]⟩
    let b₀ : (componentsSubcomplex B U : SSet.{u}) _⦋0⦌ :=
      ⟨b, fun v ↦ by rwa [Subsingleton.elim (SimplexCategory.const ⦋0⦌ (op ⦋0⦌).unop v) (𝟙 _),
        op_id, Functor.map_id_apply]⟩
    obtain ⟨t, ht₁, ht₂⟩ := DiscretePresheaf.exists_pullback_vertex (j ≫ l) q x₀ b₀ hbx.symm
    refine ⟨t, congrArg (j.app (op ⦋0⦌)) ht₁, DiscretePresheaf.pullback_ext_simplex ?_ ?_⟩
    · refine ((NatTrans.comp_app_apply θ _ (op ⦋0⦌) t).symm.trans ?_).trans h₁.symm
      rw [pullback.lift_fst, NatTrans.comp_app_apply, NatTrans.comp_app_apply, ht₁]
      rfl
    · refine ((NatTrans.comp_app_apply θ _ (op ⦋0⦌) t).symm.trans ?_).trans h₂.symm
      rw [pullback.lift_snd, NatTrans.comp_app_apply, NatTrans.comp_app_apply, ht₂]
      rfl
  obtain ⟨t, ht, rfl⟩ := point hb hbx hz₁ hz₂
  obtain ⟨t', ht', rfl⟩ := point hb' hbx' hz₁' hz₂'
  suffices h : SSet.π₀.mk t = SSet.π₀.mk t' by
    rw [← SSet.mapπ₀_mk θ, ← SSet.mapπ₀_mk θ, h]
  refine hAU.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine Canon.injective_mapπ₀_componentsSubcomplex_ι PA ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  show SSet.π₀.mk (j.app _ _) = SSet.π₀.mk (j.app _ _)
  rw [ht, ht', hx]

/-- **The pairs of a theory and a chosen cap are the left halves which have one.**  The chosen
components `Q` of left halves are those whose caps have right halves as their right sides. -/
theorem exists_isWeakEquivalence_capPairs_split [SSet.KanComplex MV] [SSet.KanComplex MW]
    [SSet.KanComplex ML] {u : MU ⟶ MW} {s : MV ⟶ MW} [Fibration u]
    {l : MU ⟶ ML} {r : MV ⟶ ME} {a : ML ⟶ M₀} {e : ME ⟶ M₀} [Fibration e] {w : MW ⟶ M₀}
    (hl : l ≫ a = u ≫ w) (hr : r ≫ e = s ≫ w)
    {pL : S ⟶ ML} {pR : S ⟶ ME} (sides : IsPullback pL pR a e)
    (Φ : pullback u s ⟶ S) (hΦL : Φ ≫ pL = pullback.fst _ _ ≫ l)
    (hΦR : Φ ≫ pR = pullback.snd _ _ ≫ r) (p : B ⟶ S) [Fibration p] (U : Set (SSet.π₀ B))
    {A₀ : Set (SSet.π₀ ML)}
    (hUA : ∀ b, SSet.π₀.mk b ∈ U → SSet.π₀.mk ((p ≫ pL).app (op ⦋0⦌) b) ∈ A₀)
    (hA : Canon.IsWeakEquivalence (componentsLift A₀ ((componentsSubcomplex B U).ι ≫ p ≫ pL)
      fun z ↦ hUA _ (Canon.π₀_mk_mem_of_componentsSubcomplex U z)))
    {R₀ : Set (SSet.π₀ (pullback w e : SSet.{u}))}
    (hVR : ∀ t, SSet.π₀.mk ((pullback.lift s r hr.symm).app (op ⦋0⦌) t) ∈ R₀)
    (hR : Canon.IsWeakEquivalence (componentsLift R₀ (pullback.lift s r hr.symm) hVR))
    {Q : Set (SSet.π₀ MU)}
    (hQA : ∀ x, SSet.π₀.mk x ∈ Q → SSet.π₀.mk (l.app (op ⦋0⦌) x) ∈ A₀)
    (hgood : ∀ (x : MU _⦋0⦌) (b : B _⦋0⦌) (z : (pullback w e : SSet.{u}) _⦋0⦌),
      SSet.π₀.mk x ∈ Q →
      SSet.π₀.mk b ∈ U → (p ≫ pL).app (op ⦋0⦌) b = l.app (op ⦋0⦌) x →
      (pullback.fst w e).app (op ⦋0⦌) z = u.app (op ⦋0⦌) x →
      (pullback.snd w e).app (op ⦋0⦌) z = (p ≫ pR).app (op ⦋0⦌) b → SSet.π₀.mk z ∈ R₀)
    (hmem : ∀ (x : MU _⦋0⦌) (b : B _⦋0⦌) (z : (pullback w e : SSet.{u}) _⦋0⦌),
      SSet.π₀.mk b ∈ U → (p ≫ pL).app (op ⦋0⦌) b = l.app (op ⦋0⦌) x →
      (pullback.fst w e).app (op ⦋0⦌) z = u.app (op ⦋0⦌) x →
      (pullback.snd w e).app (op ⦋0⦌) z = (p ≫ pR).app (op ⦋0⦌) b → SSet.π₀.mk z ∈ R₀ →
      SSet.π₀.mk x ∈ Q) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift Q
      ((capPairs Φ p U).ι ≫ pullback.fst _ _ ≫ pullback.fst u s) h) := by
  let j := (componentsSubcomplex MU Q).ι
  have : Fibration j := Canon.fibration_componentsSubcomplex_ι MU Q
  let m : pullback (j ≫ u) s ⟶ pullback u s :=
    pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hm₁ : m ≫ pullback.fst u s = pullback.fst _ _ ≫ j := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd u s = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hQj : ∀ y, SSet.π₀.mk (j.app (op ⦋0⦌) y) ∈ Q := Canon.π₀_mk_mem_of_componentsSubcomplex Q
  have hwe := isWeakEquivalence_components_pullback_of_split (u := j ≫ u) (l := j ≫ l)
    (by rw [Category.assoc, hl, Category.assoc]) hr sides (m ≫ Φ)
    (by rw [Category.assoc, hΦL, reassoc_of% hm₁])
    (by rw [Category.assoc, hΦR, reassoc_of% hm₂]) p U hUA hA
    (fun y ↦ by rw [NatTrans.comp_app_apply]; exact hQA _ (hQj y)) hVR hR
    fun y b z hb hbx h₁ h₂ ↦ hgood _ b z (hQj y) hb (by rwa [NatTrans.comp_app_apply] at hbx)
      (by rwa [NatTrans.comp_app_apply] at h₁) h₂
  let P := capPairs Φ p U
  let P' := capPairs (m ≫ Φ) p U
  let t : (P : SSet.{u}) ⟶ MU := P.ι ≫ pullback.fst _ _ ≫ pullback.fst u s
  let v : (P : SSet.{u}) ⟶ MV := P.ι ≫ pullback.fst _ _ ≫ pullback.snd u s
  have ht : ∀ y, SSet.π₀.mk (t.app (op ⦋0⦌) y) ∈ Q := by
    intro y
    let k := (pullback.fst Φ p).app (op ⦋0⦌) (P.ι.app (op ⦋0⦌) y)
    let b := (pullback.snd Φ p).app (op ⦋0⦌) (P.ι.app (op ⦋0⦌) y)
    have hb : SSet.π₀.mk b ∈ U := by
      have := Canon.π₀_mk_mem_of_componentsSubcomplex _ y
      rwa [Set.mem_preimage, SSet.mapπ₀_mk] at this
    have hkb : Φ.app (op ⦋0⦌) k = p.app (op ⦋0⦌) b :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := Φ) (g := p)) (op ⦋0⦌)) _
    refine hmem _ b ((pullback.lift s r hr.symm).app (op ⦋0⦌)
      ((pullback.snd u s).app (op ⦋0⦌) k)) hb ?_ ?_ ?_ (hVR _)
    · rw [NatTrans.comp_app_apply, ← hkb, ← NatTrans.comp_app_apply, hΦL]
      rfl
    · rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := u) (g := s)) (op ⦋0⦌)) k).symm
    · rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.comp_app_apply, ← hkb,
        ← NatTrans.comp_app_apply Φ pR, hΦR]
      rfl
  let t' := componentsLift Q t ht
  have ht' : t' ≫ j = t := Canon.componentsLift_ι _ _ _
  let k : (P : SSet.{u}) ⟶ pullback (j ≫ u) s := pullback.lift t' v (by
    rw [reassoc_of% ht']
    simp only [t, v, Category.assoc, pullback.condition])
  have hk₁ : k ≫ pullback.fst _ _ = t' := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd _ _ = v := pullback.lift_snd _ _ _
  have hkm : k ≫ m = P.ι ≫ pullback.fst _ _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, reassoc_of% hk₁, ht', Category.assoc]
    · rw [Category.assoc, hm₂, hk₂, Category.assoc]
  let n : (P : SSet.{u}) ⟶ pullback (m ≫ Φ) p := pullback.lift k (P.ι ≫ pullback.snd _ _) (by
    rw [reassoc_of% hkm, Category.assoc, pullback.condition])
  have hn₁ : n ≫ pullback.fst _ _ = k := pullback.lift_fst _ _ _
  have hn₂ : n ≫ pullback.snd _ _ = P.ι ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  let F : (P : SSet.{u}) ⟶ (P' : SSet.{u}) := componentsLift _ n fun y ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hn₂]
    have := Canon.π₀_mk_mem_of_componentsSubcomplex _ y
    rwa [Set.mem_preimage, SSet.mapπ₀_mk] at this
  have hF : F ≫ P'.ι = n := Canon.componentsLift_ι _ _ _
  let G : (P' : SSet.{u}) ⟶ (P : SSet.{u}) := componentsLift _
    (P'.ι ≫ pullback.map (m ≫ Φ) p Φ p m (𝟙 _) (𝟙 _) (by simp) (by simp)) fun y ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, Category.assoc,
      pullback.lift_snd, Category.comp_id, NatTrans.comp_app_apply]
    have := Canon.π₀_mk_mem_of_componentsSubcomplex _ y
    rwa [Set.mem_preimage, SSet.mapπ₀_mk] at this
  have hG : G ≫ P.ι = P'.ι ≫ pullback.map (m ≫ Φ) p Φ p m (𝟙 _) (𝟙 _) (by simp) (by simp) :=
    Canon.componentsLift_ι _ _ _
  have hG₁ : G ≫ P.ι ≫ pullback.fst _ _ = P'.ι ≫ pullback.fst _ _ ≫ m := by
    rw [reassoc_of% hG, pullback.lift_fst]
  have hG₂ : G ≫ P.ι ≫ pullback.snd _ _ = P'.ι ≫ pullback.snd _ _ := by
    rw [reassoc_of% hG, pullback.lift_snd, Category.comp_id]
  have : IsIso F := ⟨G, (cancel_mono P.ι).1 (by
    rw [Category.assoc, hG, reassoc_of% hF]
    refine Eq.trans ?_ (Category.id_comp _).symm
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, reassoc_of% hn₁, hkm]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, hn₂]), by
    refine (cancel_mono P'.ι).1 ?_
    rw [Category.assoc, hF, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, hn₁]
      apply pullback.hom_ext
      · rw [Category.assoc, hk₁]
        refine (cancel_mono j).1 ?_
        rw [Category.assoc, ht']
        simp only [t, Category.assoc]
        rw [reassoc_of% hG₁, hm₁]
      · rw [Category.assoc, hk₂]
        simp only [v, Category.assoc]
        rw [reassoc_of% hG₁, hm₂]
    · rw [Category.assoc, hn₂, hG₂]⟩
  refine ⟨ht, ?_⟩
  have e : t' = F ≫ P'.ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ := by
    rw [reassoc_of% hF, reassoc_of% hn₁, hk₁]
  rw [show componentsLift Q _ ht = t' from rfl, e]
  exact (Canon.IsWeakEquivalence.of_isIso F).comp hwe

end CobordismProgram.Noncompact
