/-
The band of a triangulated cut surface, drawn in the universal cover.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.LiftedSheets
import Canon.Lemmas.Combinatorics.FinePattern.Band.Lifted
import Canon.Lemmas.Combinatorics.FinePattern.Band.Push
import Canon.Lemmas.Combinatorics.FinePattern.Band.TruncatedBand

/-!
# The lifted band in the universal cover

A flag triangulation of the surface of a cut develops into the universal cover, and the lifted
complex is that of the lifted graph.  So a band of the triangulation, lifted along the cocycle of
the development, is a band in the cover: it lies over the band below, the push off the boundary
lies over the push below, and both commute with the deck group.

## Main definitions and results

* `Manifold3.Pattern.LiftedSurface.bandBase`: the lifted graph drawn in the cover.
* `Manifold3.Pattern.LiftedSurface.proj_bandChart`,
  `Manifold3.Pattern.LiftedSurface.proj_pushMap`: the projection.
* `Manifold3.Pattern.LiftedSurface.bandChart_smul`,
  `Manifold3.Pattern.LiftedSurface.pushMap_smul`: the deck group.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open scoped Pointwise

namespace FinePattern.Collar

variable {V : Type} [DecidableEq V] {π : Type} [Group π] [DecidableEq π] {G : SimpleGraph V}
  {ω : V → V → π} (hω : IsCocycle (cliques G) ω) {X : Type} {b : X → V} {σ : Equiv.Perm X}
  (B : Collar G b σ)

omit [DecidableEq π] in
/-- The steps of the lifted successor lie over those below. -/
theorem liftedNext_zpow_snd (n : ℤ) (y : π × X) :
    ((B.liftedNext hω ^ n) y).2 = (σ ^ n) y.2 := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl

omit [DecidableEq π] in
/-- The steps of the lifted successor commute with the group. -/
theorem liftedNext_zpow_mul (n : ℤ) (g : π) (y : π × X) :
    (B.liftedNext hω ^ n) (g * y.1, y.2) =
      (g * ((B.liftedNext hω ^ n) y).1, ((B.liftedNext hω ^ n) y).2) := by
  let M : Equiv.Perm (π × X) := (Equiv.mulLeft g).prodCongr (Equiv.refl X)
  have h : Commute (B.liftedNext hω) M := Equiv.ext fun z => by
    show B.liftedNext hω (g * z.1, z.2) = (g * (B.liftedNext hω z).1, (B.liftedNext hω z).2)
    simp [liftedNext, liftNext, mul_assoc]
  exact Equiv.ext_iff.1 (h.zpow_left n) y

/-- A time of the middle of the strip lies in a square. -/
theorem fract_half_mem {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    (Int.fract z.1, z.2 / 2) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by linarith [hz.1], by linarith [hz.2]⟩

/-- The lifted strip lies over the strip below. -/
theorem shadow_strip_lift (y : π × X) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    shadowWeight ((B.lift hω).strip y (z.1, z.2 / 2)) = B.strip y.2 (z.1, z.2 / 2) := by
  rw [strip, B.shadow_square_lift hω _ (fract_half_mem hz), B.liftedNext_zpow_snd hω]
  rfl

/-- The group moves the strips. -/
theorem translate_strip_lift (g : π) (y : π × X) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    translateWeight g ((B.lift hω).strip y (z.1, z.2 / 2)) =
      (B.lift hω).strip (g * y.1, y.2) (z.1, z.2 / 2) := by
  rw [strip, B.translate_square_lift hω g _ (fract_half_mem hz), strip,
    B.liftedNext_zpow_mul hω]

end FinePattern.Collar

namespace Manifold3.Pattern.LiftedSurface

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  [DecidableEq G] {C : Canon.TwoSidedCut X} {deck : G ≃* Canon.deckTransformations p} {V : Type}
  [Fintype V] [DecidableEq V] {Gr : SimpleGraph V}
  {e : (cliqueComplex Gr).stdRealization ≃ₜ C.surface}
  (S : LiftedSurface C deck (cliqueComplex Gr) e)

/-- The cocycle of the development is one on the cliques. -/
theorem bandCocycle : IsCocycle (cliques Gr) S.shift where
  mul_symm a c hne h := S.isCocycle.mul_symm a c hne
    (mem_smallFaces_cliqueComplex.2 ⟨h, (Finset.card_pair hne).ge⟩)
  triangle a c d hac hcd had h := S.isCocycle.triangle a c d hac hcd had
    (mem_smallFaces_cliqueComplex.2 ⟨h, by
      rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]; omega⟩)

/-- A lifted clique with a vertex is a lifted simplex. -/
theorem simplices_lift {t : Finset (G × V)}
    (ht : t ∈ simplices (cliques (liftGraph S.bandCocycle))) (hne : t.Nonempty) :
    t ∈ simplices (liftFaces (smallFaces (cliqueComplex Gr)) S.shift) := by
  rcases ht with h | h
  · rw [cliques_liftGraph] at h
    obtain ⟨hmem, hinj, hrel⟩ := h
    by_cases h1 : t.card = 1
    · exact .inr h1
    · refine .inl ⟨mem_smallFaces_cliqueComplex.2 ⟨hmem, ?_⟩, hinj, hrel⟩
      rw [Finset.card_image_of_injOn hinj]
      have := Finset.card_pos.2 hne
      omega
  · exact .inr h

/-- The lifted graph and the lifted triangulation have the same weights. -/
theorem body_lift : body (cliques (liftGraph S.bandCocycle)) =
    body (liftFaces (smallFaces (cliqueComplex Gr)) S.shift) := by
  refine Subset.antisymm (iUnion₂_subset fun t ht x hx => ?_) (iUnion₂_subset fun t ht x hx => ?_)
  · exact mem_iUnion₂.2 ⟨t, S.simplices_lift ht (Finset.nonempty_iff_ne_empty.2 fun h => by
      simp [h, weights] at hx), hx⟩
  · refine mem_iUnion₂.2 ⟨t, ?_, hx⟩
    rcases ht with h | h
    · left
      rw [cliques_liftGraph]
      exact ⟨(mem_smallFaces_cliqueComplex.1 h.1).1, h.2⟩
    · exact .inr h

variable (hp : Canon.IsUniversalCover p)

/-- **The lifted graph drawn in the cover.** -/
def bandBase : Drawing (cliques (liftGraph S.bandCocycle)) W where
  map := (S.drawing hp).map
  continuousOn t ht := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · rw [show weights (∅ : Finset (G × V)) = ∅ from
        eq_empty_of_forall_notMem fun x hx => by simp [weights] at hx]
      exact continuousOn_empty _
    · exact (S.drawing hp).continuousOn t (S.simplices_lift ht hne)
  injOn := S.body_lift ▸ (S.drawing hp).injOn

/-- It is drawn locally finitely. -/
theorem locallyFiniteCells_bandBase [T2Space X] [LocallyPathConnectedSpace W]
    [LocallyCompactSpace W] : (S.bandBase hp).LocallyFiniteCells := fun z => by
  obtain ⟨U, hU, hfin⟩ := S.locallyFiniteCells_drawing hp z
  refine ⟨U, hU, ((hfin.image Subtype.val).preimage Subtype.val_injective.injOn).subset ?_⟩
  rintro ⟨t, ht⟩ ⟨w, hw, hwU⟩
  refine ⟨⟨t, S.simplices_lift ht ?_⟩, ⟨w, hw, hwU⟩, rfl⟩
  obtain ⟨x, hx, -⟩ := hw
  exact Finset.nonempty_iff_ne_empty.2 fun h => by simp [h, weights] at hx

/-- **It fills the lifted surface.** -/
theorem support_bandBase [LocallyPathConnectedSpace W]
    (hM : IsTopologicalManifold 2 (cliqueComplex Gr).stdRealization) :
    (S.bandBase hp).support = p ⁻¹' C.surface := by
  rw [Drawing.support, body_lift]
  exact S.support_drawing hp hM

/-- It lies over the shadow. -/
theorem proj_bandBase {x : G × V → ℝ} (hx : x ∈ body (cliques (liftGraph S.bandCocycle))) :
    ∃ h, p ((S.bandBase hp).map x) = e ⟨shadowWeight x, h⟩ := by
  rw [S.body_lift] at hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
  obtain ⟨σ, hσ⟩ := exists_isLift ht
  exact ⟨_, hσ.proj_develop hp hxt⟩

/-- It commutes with the deck group. -/
theorem bandBase_translate (g : G) {x : G × V → ℝ}
    (hx : x ∈ body (cliques (liftGraph S.bandCocycle))) :
    (S.bandBase hp).map (translateWeight g x) = deck g • (S.bandBase hp).map x := by
  rw [S.body_lift] at hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
  exact S.drawing_translate hp g ht hxt

variable {Q : Type} {b : Q → V} {σ : Equiv.Perm Q} (B : Collar Gr b σ)

/-- **The lifted band lies over the band.** -/
theorem proj_bandChart (y : G × Q) (z : ℝ × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    p ((S.bandBase hp).bandChart (B.lift S.bandCocycle) y z) =
      e ⟨B.strip y.2 (z.1, z.2 / 2), (stdRealization_cliqueComplex Gr).symm.subset
        (B.square_mem_body _ (Collar.fract_half_mem hz))⟩ := by
  obtain ⟨h, he⟩ := S.proj_bandBase hp
    ((B.lift S.bandCocycle).square_mem_body _ (Collar.fract_half_mem hz) :
      (B.lift S.bandCocycle).strip y (z.1, z.2 / 2) ∈ _)
  exact he.trans (congrArg (fun v => (e v : X))
    (Subtype.ext (B.shadow_strip_lift S.bandCocycle y hz)))

/-- **The group moves the lifted band.** -/
theorem bandChart_smul (g h : G) (a : Q) (z : ℝ × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    (S.bandBase hp).bandChart (B.lift S.bandCocycle) (g * h, a) z =
      deck g • (S.bandBase hp).bandChart (B.lift S.bandCocycle) (h, a) z := by
  refine Eq.trans ?_ (S.bandBase_translate hp g
    ((B.lift S.bandCocycle).square_mem_body _ (Collar.fract_half_mem hz) :
      (B.lift S.bandCocycle).strip (h, a) (z.1, z.2 / 2) ∈ _))
  exact congrArg (S.bandBase hp).map (B.translate_strip_lift S.bandCocycle g (h, a) hz).symm

/-- The group keeps the lifted graph. -/
theorem translateWeight_mem_body (g : G) {x : G × V → ℝ}
    (hx : x ∈ body (cliques (liftGraph S.bandCocycle))) :
    translateWeight g x ∈ body (cliques (liftGraph S.bandCocycle)) := by
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
  have hinj : Function.Injective fun v : G × V => (g * v.1, v.2) := fun a c h => by
    simp only [Prod.mk.injEq, mul_right_inj] at h
    exact Prod.ext h.1 h.2
  refine mem_iUnion₂.2 ⟨t.image fun v => (g * v.1, v.2), ?_,
    fun v => hxt.1 _, fun v hv => hxt.2.1 _ fun h => hv (Finset.mem_image.2 ⟨_, h, by simp⟩), ?_⟩
  · rcases ht with ⟨h3, hcl⟩ | h
    · refine .inl ⟨by rwa [Finset.card_image_of_injective _ hinj], fun u hu v hv hne => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨had, he⟩ := hcl ha hc fun h => hne (h ▸ rfl)
      exact ⟨had, by rw [he, mul_assoc]⟩
    · exact .inr (by rwa [Finset.card_image_of_injective _ hinj])
  · rw [Finset.sum_image hinj.injOn]
    simpa [translateWeight] using hxt.2.2

variable [LocallyPathConnectedSpace W]

/-- Over the surface lie the points of weights. -/
theorem exists_bandBase_eq {w : W} (hw : p w ∈ C.surface) :
    ∃ x ∈ body (cliques (liftGraph S.bandCocycle)),
      (S.bandBase hp).map x = w ∧ shadowWeight x = (e.symm ⟨p w, hw⟩ : V → ℝ) := by
  have := hp.simplyConnectedSpace
  set q := e.symm ⟨p w, hw⟩
  obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.1 q.2
  obtain ⟨a, ha⟩ := ht.1
  obtain ⟨σ, hσc, hσp, hσ⟩ := S.exists_sheet t ht a ha 1
  set u := t.image fun i => (1 * S.shift a i, i)
  have hlift : S.IsLift u σ :=
    ⟨by simp [u, Finset.image_image, Function.comp_def], ht, hσc, hσp, fun v hv hv' => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      rw [hσ i hi, pointAt]⟩
  obtain ⟨x, hx, hxw⟩ := (cell_eq_range hp hlift).ge (mem_range_self ⟨_, hqt⟩)
  have hproj : p w = p ((S.drawing hp).map x) := by
    rw [hxw, hσp]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨p w, hw⟩)).symm
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap hproj
  obtain ⟨g, rfl⟩ := deck.surjective δ
  have hxb : x ∈ body (cliques (liftGraph S.bandCocycle)) := by
    have hone : ∀ {c d : V}, c ∈ t → d ∈ t → c ≠ d → Gr.Adj c d := fun hc hd hne =>
      ht.2.2 (Finset.mem_coe.2 hc) (Finset.mem_coe.2 hd) hne
    refine mem_iUnion₂.2 ⟨u, .inl ⟨(Finset.card_image_le).trans ht.2.1, fun v hv v' hv' hne => ?_⟩,
      hx⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv'
    have hkl : k ≠ l := fun h => hne (h ▸ rfl)
    refine ⟨hone hk hl hkl, ?_⟩
    simp only [one_mul]
    rcases eq_or_ne a k with rfl | hak
    · rw [S.shift_self, one_mul]
    rcases eq_or_ne a l with rfl | hal
    · rw [S.shift_self, S.bandCocycle.mul_symm_of_adj (hone ha hk hak)]
    rw [S.bandCocycle.mul_of_adj (hone ha hk hak) (hone hk hl hkl) (hone ha hl hal)]
  have hxw' : (S.bandBase hp).map (translateWeight g x) = w := by
    rw [S.bandBase_translate hp g hxb]
    exact hδ
  have hx' := S.translateWeight_mem_body g hxb
  refine ⟨_, hx', hxw', ?_⟩
  obtain ⟨h, he⟩ := S.proj_bandBase hp hx'
  rw [hxw'] at he
  exact congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext he) :
    e.symm ⟨p w, hw⟩ = _).symm

/-- **The push lies over the push below.** -/
theorem proj_pushMap {w : W} (hw : p w ∈ C.surface) :
    p ((S.bandBase hp).pushMap (B.lift S.bandCocycle) w) =
      e ⟨B.shrink (e.symm ⟨p w, hw⟩), B.shrink_mem _⟩ := by
  obtain ⟨x, hx, rfl, hsh⟩ := S.exists_bandBase_eq hp hw
  rw [Drawing.pushMap_map _ _ hx]
  obtain ⟨h, he⟩ := S.proj_bandBase hp ((B.lift S.bandCocycle).mapsTo_shrink hx)
  refine he.trans (congrArg (fun v => (e v : X)) (Subtype.ext ?_))
  show shadowWeight _ = B.shrink _
  rw [B.shadow_shrink_lift S.bandCocycle hx, hsh]

/-- **The push commutes with the group.** -/
theorem pushMap_smul (g : G) {w : W} (hw : p w ∈ C.surface) :
    (S.bandBase hp).pushMap (B.lift S.bandCocycle) (deck g • w) =
      deck g • (S.bandBase hp).pushMap (B.lift S.bandCocycle) w := by
  obtain ⟨x, hx, rfl, -⟩ := S.exists_bandBase_eq hp hw
  have hx' := S.translateWeight_mem_body g hx
  rw [← S.bandBase_translate hp g hx, Drawing.pushMap_map _ _ hx', Drawing.pushMap_map _ _ hx]
  show (S.bandBase hp).map ((B.lift _).shrink _) = _ • (S.bandBase hp).map ((B.lift _).shrink x)
  rw [← B.translate_shrink_lift S.bandCocycle g hx,
    S.bandBase_translate hp g ((B.lift S.bandCocycle).mapsTo_shrink hx)]

end Manifold3.Pattern.LiftedSurface

end
