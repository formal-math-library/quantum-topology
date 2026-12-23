import Canon.Lemmas.HigherCat.KanFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Pairs of a theory and a cap

Let theories be pairs of a left and a right half agreeing on their common part, and let a cap be
attached along a boundary which is a pair of a left and a right side.  If over the chosen
components the caps are their left sides, and the right halves are the right sides with given
common part on the components that occur, then the pairs of a theory and a chosen cap on its
boundary are the left halves.

## Main results

* `CobordismLow.Local.isWeakEquivalence_components_pullback_of_split`: the comparison.
* `CobordismLow.Local.isWeakEquivalence_components_pullback_of_map`,
  `isWeakEquivalence_components_pullback_of_base`,
  `isWeakEquivalence_components_pullback_of_isHomotopic`: pairs along an equivalent theory, over
  an equivalent boundary and along a homotopic attaching map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)

universe u

namespace CobordismLow.Local

variable {X X' B S S' K : SSet.{u}}

/-- The pairs whose cap lies in chosen components. -/
noncomputable abbrev capPairs (f : X ⟶ S) (p : B ⟶ S) (U : Set (SSet.π₀ B)) :
    (pullback f p).Subcomplex :=
  componentsSubcomplex (pullback f p) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)

/-- A weak equivalence of fibre products which keeps the caps restricts to one of the pairs with
chosen caps. -/
theorem isWeakEquivalence_capPairs_lift {f : X ⟶ S} {p : B ⟶ S} {f' : X' ⟶ S'} {p' : B ⟶ S'}
    [SSet.KanComplex (pullback f p)] [SSet.KanComplex (pullback f' p')]
    {φ : pullback f p ⟶ pullback f' p'} (hφ : Canon.IsWeakEquivalence φ)
    (hsnd : φ ≫ pullback.snd _ _ = pullback.snd _ _) (U : Set (SSet.π₀ B)) :
    ∃ g : (capPairs f p U : SSet.{u}) ⟶ (capPairs f' p' U : SSet.{u}),
      g ≫ (capPairs f' p' U).ι = (capPairs f p U).ι ≫ φ ∧ Canon.IsWeakEquivalence g := by
  have hiff : ∀ c, c ∈ SSet.mapπ₀ (pullback.snd f p) ⁻¹' U ↔
      SSet.mapπ₀ φ c ∈ SSet.mapπ₀ (pullback.snd f' p') ⁻¹' U := fun c ↦ by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Set.mem_preimage, Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
      ← NatTrans.comp_app_apply, hsnd]
  refine ⟨componentsLift _ ((capPairs f p U).ι ≫ φ) fun z ↦ ?_, Canon.componentsLift_ι _ _ _,
    Canon.isWeakEquivalence_componentsLift hφ hiff (Canon.componentsLift_ι _ _ _)⟩
  rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk φ]
  exact (hiff _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)

/-- Pairs along an equivalent theory. -/
theorem isWeakEquivalence_components_pullback_of_map [SSet.KanComplex X] [SSet.KanComplex X']
    {a : X ⟶ X'} (ha : Canon.IsWeakEquivalence a) (f : X' ⟶ S) (p : B ⟶ S) [Fibration p]
    (U : Set (SSet.π₀ B)) {ev : X' ⟶ K}
    (h : Canon.IsWeakEquivalence ((capPairs f p U).ι ≫ pullback.fst _ _ ≫ ev)) :
    Canon.IsWeakEquivalence ((capPairs (a ≫ f) p U).ι ≫ pullback.fst _ _ ≫ a ≫ ev) := by
  let φ : pullback (a ≫ f) p ⟶ pullback f p :=
    pullback.map _ _ _ _ a (𝟙 _) (𝟙 _) (by simp) (by simp)
  have := Canon.fibration_pullback_fst (a ≫ f) p
  have := Canon.fibration_pullback_fst f p
  have : SSet.KanComplex (pullback (a ≫ f) p) :=
    isFibrant_of_fibration (pullback.fst (a ≫ f) p)
  have : SSet.KanComplex (pullback f p) := isFibrant_of_fibration (pullback.fst f p)
  have hφ : Canon.IsWeakEquivalence φ := by
    refine ha.of_isPullback (p := pullback.fst f p) (c := pullback.fst (a ≫ f) p) ?_
    refine IsPullback.of_right (h₁₂ := pullback.snd f p) (h₂₂ := f) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback f p).flip
    rw [pullback.lift_snd, Category.comp_id]
    exact (IsPullback.of_hasPullback (a ≫ f) p).flip
  obtain ⟨g, hg, hg'⟩ := isWeakEquivalence_capPairs_lift hφ
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) U
  have hφf : φ ≫ pullback.fst f p = pullback.fst _ _ ≫ a := pullback.lift_fst _ _ _
  have e : g ≫ (capPairs f p U).ι ≫ pullback.fst f p ≫ ev =
      (capPairs (a ≫ f) p U).ι ≫ pullback.fst _ _ ≫ a ≫ ev := by
    rw [reassoc_of% hg, reassoc_of% hφf]
  rw [← e]
  exact hg'.comp h

/-- Pairs over an equivalent boundary. -/
theorem isWeakEquivalence_components_pullback_of_base [SSet.KanComplex X] [SSet.KanComplex S]
    [SSet.KanComplex S'] {r : S ⟶ S'} (hr : Canon.IsWeakEquivalence r)
    (f : X ⟶ S) (p : B ⟶ S) [Fibration p] [Fibration (p ≫ r)] (U : Set (SSet.π₀ B))
    {ev : X ⟶ K}
    (h : Canon.IsWeakEquivalence ((capPairs (f ≫ r) (p ≫ r) U).ι ≫ pullback.fst _ _ ≫ ev)) :
    Canon.IsWeakEquivalence ((capPairs f p U).ι ≫ pullback.fst _ _ ≫ ev) := by
  let φ : pullback f p ⟶ pullback (f ≫ r) (p ≫ r) :=
    pullback.map _ _ _ _ (𝟙 _) (𝟙 _) r (by simp) (by simp)
  have hφ : Canon.IsWeakEquivalence φ := by
    have hψ : Canon.IsWeakEquivalence (pullback.map p f (p ≫ r) (f ≫ r) (𝟙 B) (𝟙 X) r (by simp)
        (by simp)) :=
      Canon.IsWeakEquivalence.pullback_map _ _ (.of_isIso _) (.of_isIso _) hr
    have e : φ = (pullbackSymmetry f p).hom ≫ pullback.map p f (p ≫ r) (f ≫ r) (𝟙 B) (𝟙 X) r
        (by simp) (by simp) ≫ (pullbackSymmetry (p ≫ r) (f ≫ r)).hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst,
          pullback.lift_snd, pullbackSymmetry_hom_comp_snd_assoc, Category.comp_id]
      · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd,
          pullback.lift_fst, pullbackSymmetry_hom_comp_fst_assoc, Category.comp_id]
    rw [e]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp (hψ.comp (.of_isIso _))
  have := Canon.fibration_pullback_fst f p
  have := Canon.fibration_pullback_fst (f ≫ r) (p ≫ r)
  have : SSet.KanComplex (pullback f p) := isFibrant_of_fibration (pullback.fst f p)
  have : SSet.KanComplex (pullback (f ≫ r) (p ≫ r)) :=
    isFibrant_of_fibration (pullback.fst (f ≫ r) (p ≫ r))
  obtain ⟨g, hg, hg'⟩ := isWeakEquivalence_capPairs_lift hφ
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) U
  have e : g ≫ (capPairs (f ≫ r) (p ≫ r) U).ι ≫ pullback.fst (f ≫ r) (p ≫ r) ≫ ev =
      (capPairs f p U).ι ≫ pullback.fst _ _ ≫ ev := by
    have hφf : φ ≫ pullback.fst _ _ = pullback.fst f p ≫ 𝟙 X := pullback.lift_fst _ _ _
    rw [reassoc_of% hg, reassoc_of% hφf]
  rw [← e]
  exact hg'.comp h

/-- Pairs along a homotopic attaching map. -/
theorem isWeakEquivalence_components_pullback_of_isHomotopic [SSet.KanComplex X]
    [SSet.KanComplex S] {f f' : X ⟶ S} (hf : Canon.IsHomotopic f f')
    (p : B ⟶ S) [Fibration p] (U : Set (SSet.π₀ B)) {ev : X ⟶ K}
    (h : Canon.IsWeakEquivalence ((capPairs f' p U).ι ≫ pullback.fst _ _ ≫ ev)) :
    Canon.IsWeakEquivalence ((capPairs f p U).ι ≫ pullback.fst _ _ ≫ ev) := by
  obtain ⟨H, h₀, h₁⟩ := hf.exists_homotopy
  -- a Kan model of the cylinder
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp (fst X (Δ[1] : SSet.{u}))
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have : HasLiftingProperty d.i (terminal.from S) :=
    d.hi _ ((SSet.modelCategoryQuillen.fibration_iff _).1
      (inferInstanceAs (Fibration (terminal.from S))))
  have sqH : CommSq H d.i (terminal.from S) (terminal.from d.Z) := ⟨terminal.hom_ext _ _⟩
  let H' : d.Z ⟶ S := sqH.lift
  have side : ∀ {e : X ⟶ X ⊗ Δ[1]} {k : X ⟶ S} (_ : e ≫ H = k)
      (_ : Canon.IsWeakEquivalence e) (_ : e ≫ fst _ _ = 𝟙 X),
      Canon.IsWeakEquivalence ((capPairs H' p U).ι ≫ pullback.fst _ _ ≫ d.p ≫ ev) ↔
        Canon.IsWeakEquivalence ((capPairs k p U).ι ≫ pullback.fst _ _ ≫ ev) := by
    intro e k he hwe hfst
    let j : X ⟶ d.Z := e ≫ d.i
    have hj : j ≫ H' = k := by rw [Category.assoc, sqH.fac_left, he]
    have hjp : j ≫ d.p = 𝟙 X := by rw [Category.assoc, d.fac, hfst]
    have hjw : Canon.IsWeakEquivalence j := hwe.comp (.of_anodyne d.hi)
    subst hj
    have := Canon.fibration_pullback_fst (j ≫ H') p
    have := Canon.fibration_pullback_fst H' p
    let φ : pullback (j ≫ H') p ⟶ pullback H' p :=
      pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hφ : Canon.IsWeakEquivalence φ := by
      refine hjw.of_isPullback (p := pullback.fst H' p) (c := pullback.fst (j ≫ H') p) ?_
      refine IsPullback.of_right (h₁₂ := pullback.snd H' p) (h₂₂ := H') ?_
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback H' p).flip
      rw [pullback.lift_snd, Category.comp_id]
      exact (IsPullback.of_hasPullback (j ≫ H') p).flip
    have : SSet.KanComplex (pullback (j ≫ H') p) :=
      isFibrant_of_fibration (pullback.fst (j ≫ H') p)
    have : SSet.KanComplex (pullback H' p) := isFibrant_of_fibration (pullback.fst H' p)
    obtain ⟨g, hg, hg'⟩ := isWeakEquivalence_capPairs_lift hφ
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) U
    have e' : g ≫ (capPairs H' p U).ι ≫ pullback.fst _ _ ≫ d.p ≫ ev =
        (capPairs (j ≫ H') p U).ι ≫ pullback.fst _ _ ≫ ev := by
      have hφf : φ ≫ pullback.fst H' p = pullback.fst _ _ ≫ j := pullback.lift_fst _ _ _
      rw [reassoc_of% hg, reassoc_of% hφf, reassoc_of% hjp]
    rw [← e']
    exact (Canon.IsWeakEquivalence.comp_iff_right hg').symm
  exact (side h₀ (Canon.isWeakEquivalence_ι X).1 (SSet.ι₀_fst _)).1
    ((side h₁ (Canon.isWeakEquivalence_ι X).2 (SSet.ι₁_fst _)).2 h)

variable {MU MV MW ML ME M₀ : SSet.{u}}

/-- If the caps over chosen components are those components, a map into them has one cap over
each point. -/
theorem isWeakEquivalence_pullback_fst_of_componentsLift [SSet.KanComplex ML] (l : MU ⟶ ML)
    {Q : SSet.{u}} (q : Q ⟶ ML) [Fibration q] {A₀ : Set (SSet.π₀ ML)}
    (hlA : ∀ x, SSet.π₀.mk (l.app (op ⦋0⦌) x) ∈ A₀) (hqA : ∀ x, SSet.π₀.mk (q.app (op ⦋0⦌) x) ∈ A₀)
    (hA : Canon.IsWeakEquivalence (componentsLift A₀ q hqA)) :
    Canon.IsWeakEquivalence (pullback.fst l q) := by
  let j := (componentsSubcomplex ML A₀).ι
  have : Fibration j := Canon.fibration_componentsSubcomplex_ι ML A₀
  have : Fibration (componentsLift A₀ q hqA) := by
    refine Canon.fibration_of_comp_mono (i := j) ?_
    exact inferInstanceAs (Fibration q)
  have : SSet.KanComplex (componentsSubcomplex ML A₀ : SSet.{u}) := isFibrant_of_fibration j
  refine .of_rlp (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms _).rlp)
    (f' := pullback.snd l q) (f := componentsLift A₀ l hlA) ?_ hA.rlp_of_fibration)
  have hid : IsPullback (𝟙 (componentsSubcomplex ML A₀ : SSet.{u})) (𝟙 _) j j :=
    IsPullback.of_isLimit (c := PullbackCone.mk (𝟙 _) (𝟙 _) rfl) (PullbackCone.isLimitMkIdId j)
  have hl₀ : IsPullback (componentsLift A₀ l hlA) (𝟙 MU) j l := by
    simpa only [j, Category.comp_id, Canon.componentsLift_ι] using
      (IsPullback.of_vert_isIso ⟨by simp⟩ :
        IsPullback (componentsLift A₀ l hlA) (𝟙 MU) (𝟙 _) (componentsLift A₀ l hlA)).paste_horiz
        hid
  refine IsPullback.of_bot ?_ ?_ hl₀
  · rw [Category.comp_id]
    exact (IsPullback.of_hasPullback l q).flip
  · exact (cancel_mono j).1 (by
      simp only [j, Category.assoc, Canon.componentsLift_ι]
      exact pullback.condition.symm)

/-- The left halves with a point over their left sides map by a fibration to the middles with a
right side. -/
theorem fibration_lift_halves {u : MU ⟶ MW} [Fibration u] {l : MU ⟶ ML} {a : ML ⟶ M₀}
    {e : ME ⟶ M₀} {w : MW ⟶ M₀} (hl : l ≫ a = u ≫ w) {pL : S ⟶ ML} {pR : S ⟶ ME}
    (sides : IsPullback pL pR a e) {Q : SSet.{u}} (c : Q ⟶ S) [Fibration c] {q : Q ⟶ ML}
    {cR : Q ⟶ ME} (h : (pullback.fst l q ≫ u) ≫ w = (pullback.snd l q ≫ cR) ≫ e)
    (hq : c ≫ pL = q) (hR : c ≫ pR = cR) :
    Fibration (pullback.lift _ _ h : pullback l q ⟶ pullback w e) := by
  subst hq hR
  let θ₁ : pullback l (c ≫ pL) ⟶ pullback l pL :=
    pullback.map _ _ _ _ (𝟙 _) c (𝟙 _) (by simp) (by simp)
  have : Fibration θ₁ := by
    refine HigherCat.fibration_of_isPullback (p := c) (k := pullback.snd l (c ≫ pL))
      (f := pullback.snd l pL) ?_
    refine IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm
      (IsPullback.of_hasPullback l pL).flip
    rw [pullback.lift_fst, Category.comp_id]
    exact (IsPullback.of_hasPullback l (c ≫ pL)).flip
  let θ₂ : pullback l pL ⟶ pullback w e :=
    pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _ ≫ pR) (by
      rw [Category.assoc, ← hl, pullback.condition_assoc, sides.w, Category.assoc])
  have : Fibration θ₂ := by
    refine HigherCat.fibration_of_isPullback (p := u) (k := pullback.fst l pL)
      (f := pullback.fst w e) ?_
    refine (IsPullback.of_right (h₁₂ := pullback.snd w e) (h₂₂ := w) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback w e).flip).flip
    rw [pullback.lift_snd, ← hl]
    exact (IsPullback.of_hasPullback l pL).flip.paste_horiz sides.flip
  have e' : pullback.lift _ _ h = θ₁ ≫ θ₂ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc]
  rw [e']
  infer_instance

/-- Pairs of a theory and a chosen cap are the pairs of a left half with a chosen cap and a right
half agreeing in the middle. -/
theorem isWeakEquivalence_capPairs_of_fibre {u : MU ⟶ MW} {s : MV ⟶ MW} {l : MU ⟶ ML}
    {r : MV ⟶ ME} {a : ML ⟶ M₀} {e : ME ⟶ M₀} {w : MW ⟶ M₀} (hr : r ≫ e = s ≫ w)
    {pL : S ⟶ ML} {pR : S ⟶ ME} (sides : IsPullback pL pR a e)
    (Φ : pullback u s ⟶ S) (hΦL : Φ ≫ pL = pullback.fst _ _ ≫ l)
    (hΦR : Φ ≫ pR = pullback.snd _ _ ≫ r) (p : B ⟶ S) (U : Set (SSet.π₀ B))
    {R₀ : Set (SSet.π₀ (pullback w e : SSet.{u}))}
    (hwA : (pullback.fst l ((componentsSubcomplex B U).ι ≫ p ≫ pL) ≫ u) ≫ w =
      (pullback.snd l ((componentsSubcomplex B U).ι ≫ p ≫ pL) ≫
        (componentsSubcomplex B U).ι ≫ p ≫ pR) ≫ e)
    (hθ : ∀ z, SSet.π₀.mk ((pullback.lift _ _ hwA).app (op ⦋0⦌) z) ∈ R₀)
    (hVR : ∀ t, SSet.π₀.mk ((pullback.lift s r hr.symm).app (op ⦋0⦌) t) ∈ R₀)
    (hP : Canon.IsWeakEquivalence (pullback.fst (componentsLift R₀ (pullback.lift _ _ hwA) hθ)
      (componentsLift R₀ (pullback.lift s r hr.symm) hVR)))
    (hAU : Canon.IsWeakEquivalence (pullback.fst l ((componentsSubcomplex B U).ι ≫ p ≫ pL))) :
    Canon.IsWeakEquivalence ((capPairs Φ p U).ι ≫ pullback.fst _ _ ≫ pullback.fst u s) := by
  let i := (componentsSubcomplex B U).ι
  let q := i ≫ p ≫ pL
  let θ : pullback l q ⟶ pullback w e :=
    pullback.lift (pullback.fst l q ≫ u) (pullback.snd l q ≫ i ≫ p ≫ pR) hwA
  let θ₀ := componentsLift R₀ θ hθ
  let t₀ := componentsLift R₀ (pullback.lift s r hr.symm) hVR
  let P := capPairs Φ p U
  let x : (P : SSet.{u}) ⟶ MU := P.ι ≫ pullback.fst _ _ ≫ pullback.fst u s
  let b : (P : SSet.{u}) ⟶ (componentsSubcomplex B U : SSet.{u}) :=
    componentsLift U (P.ι ≫ pullback.snd _ _) fun z ↦ by
      have hz := Canon.π₀_mk_mem_of_componentsSubcomplex _ z
      rwa [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply] at hz
  have hb : b ≫ i = P.ι ≫ pullback.snd _ _ := Canon.componentsLift_ι _ _ _
  have hxb : x ≫ l = b ≫ q := by
    simp only [x, q, Category.assoc, reassoc_of% hb]
    rw [← hΦL, pullback.condition_assoc]
  let toA : (P : SSet.{u}) ⟶ pullback l q := pullback.lift x b hxb
  have hto : toA ≫ θ₀ = (P.ι ≫ pullback.fst _ _ ≫ pullback.snd u s) ≫ t₀ := by
    refine (cancel_mono (componentsSubcomplex _ R₀).ι).1 ?_
    simp only [θ₀, t₀, Category.assoc, Canon.componentsLift_ι]
    apply pullback.hom_ext
    · simp only [θ, toA, x, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.condition]
    · simp only [θ, toA, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        reassoc_of% hb]
      rw [← hΦR, pullback.condition_assoc]
  let F : (P : SSet.{u}) ⟶ pullback θ₀ t₀ := pullback.lift toA _ hto
  let xZ : pullback θ₀ t₀ ⟶ MU := pullback.fst θ₀ t₀ ≫ pullback.fst l q
  let bZ : pullback θ₀ t₀ ⟶ B := pullback.fst θ₀ t₀ ≫ pullback.snd l q ≫ i
  have hθt : pullback.fst θ₀ t₀ ≫ θ = pullback.snd θ₀ t₀ ≫ pullback.lift s r hr.symm := by
    have h := pullback.condition (f := θ₀) (g := t₀) =≫ (componentsSubcomplex _ R₀).ι
    rwa [Category.assoc, Category.assoc] at h
  have hθf : θ ≫ pullback.fst w e = pullback.fst l q ≫ u := pullback.lift_fst _ _ _
  have hθs : θ ≫ pullback.snd w e = pullback.snd l q ≫ i ≫ p ≫ pR := pullback.lift_snd _ _ _
  have hus : xZ ≫ u = pullback.snd θ₀ t₀ ≫ s := by
    rw [Category.assoc, ← hθf, reassoc_of% hθt, pullback.lift_fst]
  have hΦb : pullback.lift xZ (pullback.snd θ₀ t₀) hus ≫ Φ = bZ ≫ p := by
    refine sides.hom_ext ?_ ?_
    · rw [Category.assoc, hΦL, pullback.lift_fst_assoc]
      simp only [xZ, bZ, Category.assoc]
      rw [pullback.condition]
    · rw [Category.assoc, hΦR, pullback.lift_snd_assoc]
      simp only [bZ, Category.assoc]
      rw [← hθs, reassoc_of% hθt, pullback.lift_snd]
  let G : pullback θ₀ t₀ ⟶ (P : SSet.{u}) := componentsLift _ (pullback.lift _ _ hΦb) fun z ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_snd]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex U _
  have hGι : G ≫ P.ι = pullback.lift _ _ hΦb := Canon.componentsLift_ι _ _ _
  have hF₁ : F ≫ pullback.fst θ₀ t₀ = toA := pullback.lift_fst _ _ _
  have hF₂ : F ≫ pullback.snd θ₀ t₀ = P.ι ≫ pullback.fst _ _ ≫ pullback.snd u s :=
    pullback.lift_snd _ _ _
  have hA₁ : toA ≫ pullback.fst l q = x := pullback.lift_fst _ _ _
  have hA₂ : toA ≫ pullback.snd l q = b := pullback.lift_snd _ _ _
  have : IsIso F := ⟨G, (cancel_mono P.ι).1 (by
    rw [Category.assoc, hGι, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, reassoc_of% hF₁, hA₁]
        exact (Category.assoc _ _ _).symm
      · rw [Category.assoc, pullback.lift_snd, hF₂, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, reassoc_of% hF₁, reassoc_of% hA₂, hb]), by
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, hF₁]
      apply pullback.hom_ext
      · rw [Category.assoc, hA₁, reassoc_of% hGι, pullback.lift_fst_assoc, pullback.lift_fst]
      · refine (cancel_mono i).1 ?_
        simp only [Category.assoc]
        rw [reassoc_of% hA₂, hb, reassoc_of% hGι, pullback.lift_snd]
    · rw [Category.id_comp, Category.assoc, hF₂, reassoc_of% hGι, pullback.lift_fst_assoc,
        pullback.lift_snd]⟩
  have key := ((Canon.IsWeakEquivalence.of_isIso F).comp hP).comp hAU
  rw [hF₁, hA₁] at key
  exact key

/-- **The pairs of a theory and a chosen cap are the left halves.** -/
theorem isWeakEquivalence_components_pullback_of_split [SSet.KanComplex MV] [SSet.KanComplex MW]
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
    (hlA : ∀ x, SSet.π₀.mk (l.app (op ⦋0⦌) x) ∈ A₀)
    {R₀ : Set (SSet.π₀ (pullback w e : SSet.{u}))}
    (hVR : ∀ t, SSet.π₀.mk ((pullback.lift s r hr.symm).app (op ⦋0⦌) t) ∈ R₀)
    (hR : Canon.IsWeakEquivalence (componentsLift R₀ (pullback.lift s r hr.symm) hVR))
    (hgood : ∀ (x : MU _⦋0⦌) (b : B _⦋0⦌) (z : (pullback w e : SSet.{u}) _⦋0⦌),
      SSet.π₀.mk b ∈ U → (p ≫ pL).app (op ⦋0⦌) b = l.app (op ⦋0⦌) x →
      (pullback.fst w e).app (op ⦋0⦌) z = u.app (op ⦋0⦌) x →
      (pullback.snd w e).app (op ⦋0⦌) z = (p ≫ pR).app (op ⦋0⦌) b → SSet.π₀.mk z ∈ R₀) :
    Canon.IsWeakEquivalence ((capPairs Φ p U).ι ≫ pullback.fst _ _ ≫ pullback.fst u s) := by
  let i := (componentsSubcomplex B U).ι
  let q := i ≫ p ≫ pL
  have : Fibration i := Canon.fibration_componentsSubcomplex_ι B U
  have : Fibration pL := HigherCat.fibration_of_isPullback sides.flip
  have : Fibration (componentsSubcomplex ML A₀).ι := Canon.fibration_componentsSubcomplex_ι ML A₀
  -- over the left halves the caps are unique
  have hAU : Canon.IsWeakEquivalence (pullback.fst l q) :=
    isWeakEquivalence_pullback_fst_of_componentsLift l q hlA _ hA
  have hwA : (pullback.fst l q ≫ u) ≫ w = (pullback.snd l q ≫ i ≫ p ≫ pR) ≫ e := by
    simp only [Category.assoc]
    rw [← hl, pullback.condition_assoc, ← sides.w]
    simp only [q, Category.assoc]
  let θ : pullback l q ⟶ pullback w e := pullback.lift _ _ hwA
  have : Fibration θ :=
    fibration_lift_halves hl sides (i ≫ p) hwA (Category.assoc _ _ _) (Category.assoc _ _ _)
  have hθ : ∀ z, SSet.π₀.mk (θ.app (op ⦋0⦌) z) ∈ R₀ := fun z ↦ by
    refine hgood ((pullback.fst l q).app _ z) (i.app _ ((pullback.snd l q).app _ z)) _
      (Canon.π₀_mk_mem_of_componentsSubcomplex U _) ?_ ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := l) (g := q)) (op ⦋0⦌)) z).symm
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst _ _ hwA) (op ⦋0⦌)) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_snd _ _ hwA) (op ⦋0⦌)) z
  let θ₀ := componentsLift R₀ θ hθ
  let t₀ := componentsLift R₀ (pullback.lift s r hr.symm) hVR
  have : Fibration (componentsSubcomplex _ R₀).ι := Canon.fibration_componentsSubcomplex_ι _ R₀
  have : Fibration θ₀ := by
    refine Canon.fibration_of_comp_mono (i := (componentsSubcomplex _ R₀).ι) ?_
    exact inferInstanceAs (Fibration θ)
  have := Canon.fibration_pullback_fst w e
  have : SSet.KanComplex (pullback w e) := isFibrant_of_fibration (pullback.fst w e)
  have : SSet.KanComplex (componentsSubcomplex _ R₀ : SSet.{u}) :=
    isFibrant_of_fibration (componentsSubcomplex _ R₀).ι
  have hP : Canon.IsWeakEquivalence (pullback.fst θ₀ t₀) :=
    hR.of_isPullback (p := θ₀) (c := pullback.snd θ₀ t₀) (IsPullback.of_hasPullback θ₀ t₀)
  exact isWeakEquivalence_capPairs_of_fibre hr sides Φ hΦL hΦR p U hwA hθ hVR hP hAU

end CobordismLow.Local
