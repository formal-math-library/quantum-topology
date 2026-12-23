/-
A flat map over a disc as a flat map over a larger disc.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.FoamCategories.Ball.Proofs.TangleAlgebra.EnlargedTerms
import Canon.Lemmas.FloerLinks.FlatMap.Enlarge
import Canon.Lemmas.FloerLinks.FlatMap.Products

/-!
# Flat maps in larger discs

A flat map over a disc is one over every larger disc outside which the diagrams agree.  The larger
piece is the small one between two products with the walls beside it.  A foam is a product near its
two planes, so a change of height that is the identity over the rim of the larger disc takes this
piece to the small one with the walls beside it.

## Main definitions

* `FloerLinks.EventValues.sandwichLevel`: the change of height that takes up the two products.

## Main results

* `FloerLinks.EventValues.mem_sandwichFoam_iff`: the sandwich is the foam with changed heights.
* `FloerLinks.EventValues.exists_isFlatMap_enlarged`: **the flat map in the larger disc**.
-/

noncomputable section

open FoamCat Set GlFoam

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- **Near its two planes a foam between webs is the products of the webs.** -/
theorem exists_productBands (W : FoamBetween Γ Γ') : ∃ δ ∈ Ioo (0 : ℝ) (1 / 8), ∀ (q : ℝ × ℝ) t,
    (t ∈ Icc 0 δ → ((q, t) ∈ foamSupport W ↔ q ∈ webSupport Γ)) ∧
      (t ∈ Icc (1 - δ) 1 → ((q, t) ∈ foamSupport W ↔ q ∈ webSupport Γ')) := by
  classical
  obtain ⟨ε, hε, fan, hfan, hcover⟩ := W.lower_collar
  obtain ⟨ε', hε', fan', hfan', hcover'⟩ := W.upper_collar
  let H : Finset ℝ := insert (1 / 3) <| insert ε
    (insert ε' (((Finset.univ : Finset (Fin W.numTriangles × Fin 3)).image
    fun p => (W.vertex p.1 p.2).2).filter (0 < ·) ∪
    ((Finset.univ : Finset (Fin W.numTriangles × Fin 3)).image
      fun p => 1 - (W.vertex p.1 p.2).2).filter (0 < ·)))
  have hne : H.Nonempty := Finset.insert_nonempty _ _
  set δ := H.min' hne / 3
  have hle : ∀ {h : ℝ}, h ∈ H → 3 * δ ≤ h := fun hh => by
    show 3 * (H.min' hne / 3) ≤ _
    linarith [H.min'_le _ hh]
  have hpos : 0 < δ := by
    refine div_pos ?_ (by norm_num)
    rw [Finset.lt_min'_iff]
    intro h hh
    simp only [H, Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at hh
    rcases hh with rfl | rfl | rfl | hh | hh
    exacts [by norm_num, hε.1, hε'.1, hh.2, hh.2]
  have hδε : 3 * δ ≤ ε := hle (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hδε' : 3 * δ ≤ ε' :=
    hle (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  refine ⟨δ, ⟨hpos, by linarith [hle (Finset.mem_insert_self (1 / 3 : ℝ) _)]⟩,
    fun q t => ⟨fun ht => ?_, fun ht => ?_⟩⟩ <;>
    constructor <;> intro hq
  · obtain ⟨u, hu⟩ := mem_iUnion.1 hq
    obtain ⟨⟨e, j⟩, rfl⟩ : u ∈ range fan := by
      by_contra hno
      have hab : ∀ i, 3 * δ ≤ (W.vertex u i).2 := fun i => hle <| by
        have h₀ : 0 < (W.vertex u i).2 :=
          lt_of_le_of_ne (W.height_mem u i).1 fun e => hno (hcover u i e.symm)
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ ?_)))
        exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(u, i), Finset.mem_univ _, rfl⟩, h₀⟩
      have : 3 * δ ≤ t := convexHull_min (t := Prod.snd ⁻¹' Ici (3 * δ)) (range_subset_iff.2 hab)
        ((convex_Ici _).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hu
      linarith [ht.2]
    obtain ⟨r, hr⟩ := (hfan e j).2
    rw [show range (W.vertex (fan (e, j))) = range (collarFan (Γ.head e) (Γ.tail e) 0 ε j) by
      rw [← funext hr]; exact ((Equiv.addRight r).surjective.range_comp _).symm] at hu
    exact mem_iUnion.2 ⟨e, segment_symm ℝ (Γ.head e) (Γ.tail e) ▸ (wall_proj hu).1⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hq
    obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ.head e) (Γ.tail e) 0 ε
      (show (q, t) ∈ _ from ⟨by rwa [segment_symm], by
        rw [segment_eq_Icc hε.1.le]; exact ⟨ht.1, by linarith [ht.2]⟩⟩))
    obtain ⟨r, hr⟩ := (hfan e j).2
    refine mem_iUnion.2 ⟨fan (e, j), convexHull_mono (range_subset_iff.2 fun k => ?_) hj⟩
    exact ⟨k + r, hr k⟩
  · obtain ⟨u, hu⟩ := mem_iUnion.1 hq
    obtain ⟨⟨e, j⟩, rfl⟩ : u ∈ range fan' := by
      by_contra hno
      have hab : ∀ i, (W.vertex u i).2 ≤ 1 - 3 * δ := fun i => by
        have h₀ : 0 < 1 - (W.vertex u i).2 :=
          sub_pos.2 (lt_of_le_of_ne (W.height_mem u i).2 fun e => hno (hcover' u i e))
        have := hle (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_filter.2
            ⟨Finset.mem_image.2 ⟨(u, i), Finset.mem_univ _, rfl⟩, h₀⟩)))) :
          1 - (W.vertex u i).2 ∈ H)
        linarith
      have : t ≤ 1 - 3 * δ :=
        convexHull_min (t := Prod.snd ⁻¹' Iic (1 - 3 * δ)) (range_subset_iff.2 hab)
          ((convex_Iic _).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hu
      linarith [ht.1]
    obtain ⟨r, hr⟩ := (hfan' e j).2
    rw [show range (W.vertex (fan' (e, j))) =
        range (collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε') j) by
      rw [← funext hr]; exact ((Equiv.addRight r).surjective.range_comp _).symm] at hu
    exact mem_iUnion.2 ⟨e, (wall_proj hu).1⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hq
    obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε')
      (show (q, t) ∈ _ from ⟨he, by
        rw [segment_symm, segment_eq_Icc (by linarith [hε'.1])]
        exact ⟨by linarith [ht.1], ht.2⟩⟩))
    obtain ⟨r, hr⟩ := (hfan' e j).2
    refine mem_iUnion.2 ⟨fan' (e, j), convexHull_mono (range_subset_iff.2 fun k => ?_) hj⟩
    exact ⟨k + r, hr k⟩

/-- The change of height from the sandwich to its middle foam, whose bands of height `δ` take up
the two products. -/
def sandwichLevel (δ t : ℝ) : ℝ :=
  min (max (δ / (1 / 2 + δ / 4) * t) (4 * t - 2)) (1 - δ / (1 / 4 + δ / 4) * (1 - t))

/-- It is continuous. -/
theorem continuous_sandwichLevel (δ : ℝ) : Continuous (sandwichLevel δ) := by
  unfold sandwichLevel
  fun_prop

/-- It increases. -/
theorem strictMono_sandwichLevel {δ : ℝ} (hδ : 0 < δ) : StrictMono (sandwichLevel δ) :=
    fun s t hst => by
  have ha : 0 < δ / (1 / 2 + δ / 4) := by positivity
  have hc : 0 < δ / (1 / 4 + δ / 4) := by positivity
  exact min_lt_min (max_lt_max (mul_lt_mul_of_pos_left hst ha) (by linarith))
    (by nlinarith)

/-- It maps the lower product and band into the band, the upper likewise, and squeezes nothing
between them. -/
theorem sandwichLevel_cases {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (t ≤ 1 / 2 + δ / 4 ∧ sandwichLevel δ t ∈ Icc 0 δ) ∨
      (1 / 2 + δ / 4 < t ∧ t < 3 / 4 - δ / 4 ∧ sandwichLevel δ t = 4 * t - 2) ∨
      (3 / 4 - δ / 4 ≤ t ∧ sandwichLevel δ t ∈ Icc (1 - δ) 1) := by
  obtain ⟨hδ₀, hδ₁⟩ := hδ
  set a := δ / (1 / 2 + δ / 4) with ha
  set c := δ / (1 / 4 + δ / 4) with hc
  have ea : a * (1 / 2 + δ / 4) = δ := by rw [ha]; field_simp
  have ec : c * (1 / 4 + δ / 4) = δ := by rw [hc]; field_simp
  have ha₀ : 0 < a := by rw [ha]; positivity
  have hc₀ : 0 < c := by rw [hc]; positivity
  have ha₁ : a < 4 := by rw [ha, div_lt_iff₀ (by positivity)]; linarith
  have hc₁ : c < 4 := by rw [hc, div_lt_iff₀ (by positivity)]; linarith
  simp only [sandwichLevel, ← ha, ← hc]
  rcases le_or_gt t (1 / 2 + δ / 4) with h | h
  · refine .inl ⟨h, ?_⟩
    have h₁ : 4 * t - 2 ≤ a * t := by nlinarith
    rw [max_eq_left h₁]
    have h₂ : a * t ≤ δ := by nlinarith
    have hc₂ : c ≤ 4 * δ := by rw [hc, div_le_iff₀ (by positivity)]; nlinarith
    have h₃ : δ ≤ 1 - c * (1 - t) := by nlinarith [ht.1]
    rw [min_eq_left (h₂.trans h₃)]
    exact ⟨mul_nonneg ha₀.le ht.1, h₂⟩
  refine .inr ?_
  have h₁ : a * t ≤ 4 * t - 2 := by nlinarith
  rw [max_eq_right h₁]
  rcases lt_or_ge t (3 / 4 - δ / 4) with h' | h'
  · refine .inl ⟨h, h', ?_⟩
    exact min_eq_left (by nlinarith)
  · refine .inr ⟨h', ?_⟩
    rw [min_eq_right (by nlinarith)]
    exact ⟨by nlinarith, by nlinarith [ht.2]⟩

/-- The planes are kept. -/
theorem sandwichLevel_ends {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) :
    sandwichLevel δ 0 = 0 ∧ sandwichLevel δ 1 = 1 := by
  obtain ⟨hδ₀, hδ₁⟩ := hδ
  constructor
  · rw [sandwichLevel, mul_zero, max_eq_left (by norm_num)]
    refine min_eq_left ?_
    have : δ / (1 / 4 + δ / 4) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  · rw [sandwichLevel, sub_self, mul_zero, sub_zero]
    exact min_eq_right (le_max_of_le_right (by norm_num))

/-- **A foam between two products is the foam with changed heights.** -/
theorem mem_sandwichFoam_iff {W : FoamBetween Γ Γ'} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8))
    (hband : ∀ (q : ℝ × ℝ) t,
      (t ∈ Icc 0 δ → ((q, t) ∈ foamSupport W ↔ q ∈ webSupport Γ)) ∧
        (t ∈ Icc (1 - δ) 1 → ((q, t) ∈ foamSupport W ↔ q ∈ webSupport Γ')))
    {q : ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (q, t) ∈ foamSupport (TangleMaps.sandwichFoam W) ↔
      (q, sandwichLevel δ t) ∈ foamSupport W := by
  have hsand : (q, t) ∈ foamSupport (TangleMaps.sandwichFoam W) ↔
      (q ∈ webSupport Γ ∧ t ≤ 1 / 2) ∨ (q, 4 * t - 2) ∈ foamSupport W ∨
        (q ∈ webSupport Γ' ∧ 3 / 4 ≤ t) := by
    rw [TangleMaps.sandwichFoam, foamSupport_stack, foamSupport_stack, foamSupport_productFoam,
      foamSupport_productFoam]
    constructor
    · rintro (⟨⟨p, s⟩, ⟨hp, hs⟩, e⟩ | ⟨_, ⟨⟨p, s⟩, hp, rfl⟩ | ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩, e⟩) <;>
        simp only [lowerHalf, upperHalf, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
      · exact .inl ⟨hp, by linarith [hs.2]⟩
      · exact .inr (.inl (by rwa [show 4 * ((s / 2 + 1) / 2) - 2 = s by ring]))
      · exact .inr (.inr ⟨hp, by linarith [hs.1]⟩)
    · rintro (⟨hp, hs⟩ | hp | ⟨hp, hs⟩)
      · exact .inl ⟨(q, 2 * t), ⟨hp, by linarith [ht.1], by linarith⟩,
          Prod.ext rfl (show 2 * t / 2 = t by ring)⟩
      · exact .inr ⟨_, .inl ⟨_, hp, rfl⟩,
          Prod.ext rfl (show ((4 * t - 2) / 2 + 1) / 2 = t by ring)⟩
      · exact .inr ⟨_, .inr ⟨(q, 4 * t - 3), ⟨hp, by linarith, by linarith [ht.2]⟩, rfl⟩,
          Prod.ext rfl (show ((4 * t - 3 + 1) / 2 + 1) / 2 = t by ring)⟩
  obtain ⟨hδ₀, hδ₁⟩ := hδ
  rw [hsand]
  rcases sandwichLevel_cases ⟨hδ₀, hδ₁⟩ ht with ⟨h, hl⟩ | ⟨h, h', he⟩ | ⟨h, hl⟩
  · rw [(hband q _).1 hl]
    constructor
    · rintro (hp | hp | ⟨-, hp⟩)
      · exact hp.1
      · exact ((hband q _).1 ⟨(snd_mem_of_mem _ hp).1, by linarith⟩).1 hp
      · linarith
    · intro hp
      rcases le_or_gt t (1 / 2) with hh | hh
      · exact .inl ⟨hp, hh⟩
      · exact .inr (.inl (((hband q _).1 ⟨by linarith, by linarith⟩).2 hp))
  · rw [he]
    exact ⟨fun hp => hp.elim (fun hp => absurd hp.2 (by linarith))
      fun hp => hp.elim id fun hp => absurd hp.2 (by linarith), fun hp => .inr (.inl hp)⟩
  · rw [(hband q _).2 hl]
    constructor
    · rintro (⟨-, hp⟩ | hp | hp)
      · linarith
      · exact ((hband q _).2 ⟨by linarith, (snd_mem_of_mem _ hp).2⟩).1 hp
      · exact hp.1
    · intro hp
      rcases le_or_gt (3 / 4) t with hh | hh
      · exact .inr (.inr ⟨hp, hh⟩)
      · exact .inr (.inl (((hband q _).2 ⟨by linarith, by linarith⟩).2 hp))

/-- **A flat map over a disc is one over a larger disc outside which the diagrams agree**, whose
piece is the small one with the walls beside it. -/
theorem exists_isFlatMap_enlarged {U₀ U : Set (ℝ × ℝ)} {D D' : DrawnDiagram} {T : LocalTerm N}
    {d : ℤ} {F : GradedChainMap N D D' d} (hF : IsFlatMap U₀ T F) (hsub : U₀ ⊆ interior U)
    (hA : AgreeOutside D D' U D.numCrossings) :
    ∃ (T' : LocalTerm N) (G : GradedChainMap N D D' d), IsFlatMap U T' G ∧
      (∀ i, G.toFun i = F.toFun i) ∧
      ∃ f g, IsRelHomeomorph (pieceRim (rimPoints D U)) T'.support
        (T.support ∪ (discSupport D U ∩ rimPoints D U₀) ×ˢ Icc (0 : ℝ) 1) f g := by
  classical
  obtain ⟨m, hA₀, hm₀, hm', hc, hd, hone, hcomp⟩ := hF
  subst hm₀
  obtain ⟨hU₀, hU₀c, hint₀, hDu, hD'u, hfit₀, hfit₀', -, -⟩ := id hA₀
  obtain ⟨hU, hUc, hint, -, -, hfit, hfit', -, -⟩ := id hA
  have hsub' : U₀ ⊆ U := hsub.trans interior_subset
  have hinner : ∀ (E : DrawnDiagram), E.IsUncoloured → FitsDisc E U D.numCrossings →
      E.numCrossings = D.numCrossings → ∀ r t : E.State,
      innerSegments U (E.resolution r) = innerSegments U (E.resolution t) :=
    fun E hu hE hn r t => innerSegments_resolution_congr hU.convex hint hu hu
      ⟨rfl, rfl, fun c c' hc _ => absurd (c.isLt.trans_eq hn) (not_lt.2 hc)⟩ hE hE r t
      fun i => by simp [innerState, hn]
  have hcl : ∀ (E : DrawnDiagram), FitsDisc E U₀ D.numCrossings → ∀ r,
      IsClearOutside U₀ (E.resolution r) := fun E hE r =>
    isClearOutside_resolution hU₀.convex hint₀ hE (hasClearSegments_of_strictConvex hU₀ hE) r
  let r₀ : D.State := fun _ => 0
  let r₀' : D'.State := fun _ => 0
  set T' := TangleMaps.enlargedTerm U₀ U (D.resolution r₀) (D'.resolution r₀') T
  have hreal : ∀ (r : D.State) (r' : D'.State), SameOuter D D' D.numCrossings r r' →
      ∀ W : FoamBetween (D.resolution r) (D'.resolution r'), T.IsRealizedBy U₀ W →
      ∃ V : FoamBetween (D.resolution r) (D'.resolution r'), T'.IsRealizedBy U V ∧
        StateSpace.foamMap N ℤ V = StateSpace.foamMap N ℤ W ∧ IsWallsOutside U V ∧
        foamSupport V = foamSupport (TangleMaps.sandwichFoam W) := fun r r' h W hW =>
    TangleMaps.exists_isRealizedBy_enlargedTerm hU hU₀ hU₀c.isClosed hsub'
      (TangleMaps.isArcEnd_resolution hU hint hfit r)
      (TangleMaps.isArcEnd_resolution hU₀ hint₀ hfit₀ r)
      (TangleMaps.isArcEnd_resolution hU₀ hint₀ hfit₀' r') (hcl D hfit₀ r) (hcl D' hfit₀' r')
      (hcl D hfit₀ r₀) (hcl D' hfit₀' r₀') (hinner D hDu hfit rfl r r₀)
      (hinner D' hD'u hfit' hm' r' r₀') (outerSegments_resolution_congr hA₀ r r' h) hW
  refine ⟨T', F, ⟨D.numCrossings, hA, rfl, hm', ?_, ?_, ?_, fun r r' => ⟨(hcomp r r').1,
    fun h => ?_⟩⟩, fun _ => rfl, ?_⟩
  · exact (TangleMaps.enlargedTerm_coeff _ _ _ _ T).trans hc
  · simp only [LocalTerm.dots] at hd
    simp [T', TangleMaps.enlargedTerm, TangleMaps.sandwichTerm, stackTerm, TangleMaps.productTerm,
      TangleMaps.innerTerm, LocalTerm.dots, hd]
  · have hprod : ∀ (E : DrawnDiagram), E.IsUncoloured → FitsDisc E U₀ D.numCrossings →
        E.numCrossings = D.numCrossings → ∀ r,
        ∀ p ∈ localPieces U₀ (productFoam (E.resolution r)), p.2 = 1 :=
        fun E hu hE hn r =>
      thickness_localPieces_productFoam (hcl E hE r)
        fun e => thickness_of_inner hU₀.convex hint₀ hu (hn ▸ hE) r e
    intro p hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩) | hp
    · exact hprod D hDu hfit₀ rfl r₀ q hq
    · exact hone a ha
    · exact hprod D' hD'u hfit₀' hm' r₀' a ha
    · obtain ⟨s, ⟨⟨e, h₁, h₂, rfl⟩, -⟩, he, -⟩ := mem_iUnion₂.1 hp
      exact he.trans (thickness_of_inner hU.convex hint hDu hfit r₀ e h₁ h₂)
  · obtain ⟨W, hW, e⟩ := (hcomp r r').2 h
    obtain ⟨V, hV, hVW, -⟩ := hreal r r' h W hW
    exact ⟨V, hV, e.trans hVW.symm⟩
  -- the shape
  have h₀ : SameOuter D D' D.numCrossings r₀ r₀' := fun _ _ _ _ => rfl
  obtain ⟨W, hW, -⟩ := (hcomp r₀ r₀').2 h₀
  obtain ⟨V, hV, -, hwalls, hsuppV⟩ := hreal r₀ r₀' h₀ W hW
  obtain ⟨δ, hδ, hband⟩ := exists_productBands W
  set B := discSupport D U ∩ rimPoints D U₀
  set O := interior U ×ˢ (univ : Set ℝ)
  have hsupp' : T'.support = closure (foamSupport (TangleMaps.sandwichFoam W) ∩ O) := by
    rw [support_eq_closure hU hwalls hV.1, hsuppV]
  have hTU : ∀ x ∈ T.support, x.1 ∈ U₀ := fun _ => fst_mem_of_mem_support hU₀.convex hW
  have hfs := RootValue.foamSupport_of_isRealizedBy hU₀ hW
  rw [closure_prod_eq, closure_Icc] at hfs
  have hdisc : IsClosed (discSupport D U) := discSegments_finite.isClosed_biUnion fun x _ => by
    rw [← convexHull_pair]; exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
  have hB : IsClosed B := hdisc.inter isClosed_closure
  have hdiag : discSupport D U ⊆ diagramSupport D := iUnion₂_subset fun _ ⟨e, _, he⟩ =>
    he ▸ subset_iUnion (fun e => segment ℝ (D.tail e) (D.head e)) e
  have hweb : discSupport D U ⊆ webSupport (D.resolution r₀) := iUnion₂_subset fun s hs => by
    obtain ⟨e, he₁, he₂⟩ := exists_resolution_of_discSegments hU.convex hint hDu hfit r₀ hs
    rw [← he₁, ← he₂]
    exact subset_iUnion (fun e => segment ℝ ((D.resolution r₀).tail e) ((D.resolution r₀).head e)) e
  have hback : ∀ q ∈ interior U, q ∈ webSupport (D.resolution r₀) → q ∈ discSupport D U :=
      fun q hq hw => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hw
    rcases isClearOutside_resolution hU.convex hint hfit
      (hasClearSegments_of_strictConvex hU hfit) r₀ e with hin | hout
    · exact mem_iUnion₂.2
        ⟨_, mem_discSegments_of_resolution hU.convex hint hfit r₀ e hin.1 hin.2, he⟩
    · exact absurd ⟨he, hq⟩ (eq_empty_iff_forall_notMem.1 hout.1 q)
  have hback' : ∀ q ∈ interior U, q ∈ diagramSupport D → q ∈ discSupport D U := fun q hq hw => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hw
    rcases hfit.2.1 e with hin | hout
    · exact mem_iUnion₂.2 ⟨_, ⟨e, hin, rfl⟩, he⟩
    · exact absurd ⟨he, hq⟩ (eq_empty_iff_forall_notMem.1 hout q)
  have hbeside : ∀ q ∈ interior U, q ∈ closure (webSupport (D.resolution r₀) \ U₀) ↔ q ∈ B := by
    refine fun q hq => ⟨fun h => ?_, fun h => ?_⟩
    · refine hB.closure_subset_iff.2 ?_ (isOpen_interior.inter_closure ⟨hq, h⟩)
      rintro x ⟨hx, hx', hxU⟩
      exact ⟨hback x hx hx', subset_closure ⟨hdiag (hback x hx hx'), hxU⟩⟩
    · refine closure_mono ?_ (isOpen_interior.inter_closure ⟨hq, h.2⟩)
      rintro x ⟨hx, hx', hxU⟩
      exact ⟨hweb (hback' x hx hx'), hxU⟩
  have hdense : closure (B ∩ interior U) = B := by
    refine subset_antisymm (hB.closure_subset_iff.2 inter_subset_left) fun q hq => ?_
    by_cases hi : q ∈ interior U
    · exact subset_closure ⟨hq, hi⟩
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 hq.1
    rw [← closure_openSegment] at hqs
    refine closure_mono ?_ (hU₀c.isClosed.isOpen_compl.inter_closure
      ⟨fun h => hi (hsub h), hqs⟩)
    rintro x ⟨hxU, hx⟩
    obtain ⟨e, he, rfl⟩ := hs
    have hxd : x ∈ discSupport D U :=
      mem_iUnion₂.2 ⟨_, ⟨e, he, rfl⟩, openSegment_subset_segment ℝ _ _ hx⟩
    exact ⟨⟨hxd, subset_closure ⟨hdiag hxd, hxU⟩⟩,
      hU.openSegment_subset he.1 he.2 (D.tail_ne_head e) hx⟩
  have hX : closure (foamSupport W ∩ O) = T.support ∪ B ×ˢ Icc (0 : ℝ) 1 := by
    have e : foamSupport W ∩ O = T.support ∪ (B ∩ interior U) ×ˢ Icc (0 : ℝ) 1 := by
      rw [hfs]
      ext x
      constructor
      · rintro ⟨hx | hx, hxO⟩
        exacts [.inl hx, .inr ⟨⟨(hbeside _ hxO.1).1 hx.1, hxO.1⟩, hx.2⟩]
      · rintro (hx | hx)
        exacts [⟨.inl hx, hsub (hTU x hx), trivial⟩,
          ⟨.inr ⟨(hbeside _ hx.1.2).2 hx.1.1, hx.2⟩, hx.1.2, trivial⟩]
    rw [e, closure_union, (isClosed_support_of_isRealizedBy hW).closure_eq, closure_prod_eq,
      hdense, closure_Icc]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := exists_continuous_zero_one_of_isClosed hU₀c.isClosed
    isOpen_interior.isClosed_compl (disjoint_left.2 fun q hq hq' => hq' (hsub hq))
  let f : Trace.Space → Trace.Space := fun x =>
    (x.1, (1 - θ x.1) * sandwichLevel δ x.2 + θ x.1 * x.2)
  have hfc : Continuous f := by
    refine continuous_fst.prodMk ?_
    exact ((continuous_const.sub (θ.continuous.comp continuous_fst)).mul
      ((continuous_sandwichLevel δ).comp continuous_snd)).add
      ((θ.continuous.comp continuous_fst).mul continuous_snd)
  have hmono : ∀ q, StrictMono fun t => (1 - θ q) * sandwichLevel δ t + θ q * t := fun q s t h => by
    have h₁ := strictMono_sandwichLevel hδ.1 h
    rcases eq_or_lt_of_le (hθ q).1 with h₂ | h₂
    · simpa [← h₂] using h₁
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 (hθ q).2))
        (mul_lt_mul_of_pos_left h h₂)
  obtain ⟨hl₀, hl₁⟩ := sandwichLevel_ends hδ
  have hinj : Function.Injective f := fun x y e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [e₁] at e₂
    exact Prod.ext e₁ ((hmono y.1).injective e₂)
  have hI : ∀ x : Trace.Space, x.2 ∈ Icc (0 : ℝ) 1 → (f x).2 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by simpa [f, hl₀] using (hmono x.1).monotone hx.1,
      by simpa [f, hl₁] using (hmono x.1).monotone hx.2⟩
  have houtside : ∀ x : Trace.Space, x.1 ∉ U₀ → x.2 ∈ Icc (0 : ℝ) 1 →
      (x ∈ foamSupport W ↔ x.1 ∈ webSupport (D.resolution r₀)) := fun x hx ht => by
    refine ⟨fun h => ?_, fun h => hW.2.2.1 ⟨⟨h, hx⟩, ht⟩⟩
    rw [hfs] at h
    rcases h with h | h
    exacts [absurd (hTU x h) hx, closure_minimal sdiff_subset
      (isClosed_iUnion_of_finite fun e => by
        rw [← convexHull_pair]; exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ))
      h.1]
  have hiff : ∀ x : Trace.Space, x.2 ∈ Icc (0 : ℝ) 1 →
      (x ∈ foamSupport (TangleMaps.sandwichFoam W) ↔ f x ∈ foamSupport W) := fun x hx => by
    rw [mem_sandwichFoam_iff hδ hband hx]
    by_cases hq : x.1 ∈ U₀
    · simp [f, hθ₀ hq]
    · have hl : sandwichLevel δ x.2 ∈ Icc (0 : ℝ) 1 :=
        ⟨hl₀ ▸ (strictMono_sandwichLevel hδ.1).monotone hx.1,
          hl₁ ▸ (strictMono_sandwichLevel hδ.1).monotone hx.2⟩
      rw [houtside (x.1, sandwichLevel δ x.2) hq hl, houtside (f x) hq (hI x hx)]
  have himage : f '' (foamSupport (TangleMaps.sandwichFoam W) ∩ O) = foamSupport W ∩ O := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hiff x (snd_mem_of_mem _ hx.1)).1 hx.1, hx.2.1, trivial⟩
    · obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
          (1 - θ y.1) * sandwichLevel δ t + θ y.1 * t = y.2 :=
        intermediate_value_Icc zero_le_one
          (f := fun t => (1 - θ y.1) * sandwichLevel δ t + θ y.1 * t)
          ((continuous_const.mul (continuous_sandwichLevel δ)).add
            (continuous_const.mul continuous_id)).continuousOn
          (by simpa [hl₀, hl₁] using snd_mem_of_mem _ hy.1)
      have ey : f (y.1, t) = y := Prod.ext rfl e
      exact ⟨(y.1, t), ⟨(hiff _ ht).2 (ey.symm ▸ hy.1), hy.2.1, trivial⟩, ey⟩
  have hcompact : IsCompact T'.support := by
    rw [hsupp']
    exact (hUc.prod isCompact_Icc).closure_of_subset fun x hx =>
      ⟨interior_subset hx.2.1, snd_mem_of_mem _ hx.1⟩
  have himg : f '' T'.support = T.support ∪ B ×ˢ Icc (0 : ℝ) 1 := by
    rw [hsupp', image_closure_of_isCompact (hsupp' ▸ hcompact) hfc.continuousOn, himage, hX]
  have hfix : ∀ x ∈ pieceRim (rimPoints D U), f x = x := by
    rintro ⟨q, t⟩ (hq | rfl | rfl)
    · simp [f, hθ₁ (rimPoints_subset hq)]
    · simp [f, hl₀]
    · simp [f, hl₁]
  refine ⟨f, Function.invFunOn f T'.support, hfc.continuousOn, ?_, fun x hx =>
    himg ▸ mem_image_of_mem f hx, fun y hy => ?_, hinj.injOn.leftInvOn_invFunOn, fun y hy => ?_,
    fun x hx => hfix x hx.2, fun y ⟨hy, hrim⟩ => ?_⟩
  · rw [← himg]
    exact Jordan.continuousOn_invFunOn hcompact hfc.continuousOn hinj.injOn
  · exact Function.invFunOn_mem (by rwa [← himg] at hy)
  · exact Function.invFunOn_eq (by rwa [← himg] at hy)
  · obtain ⟨x, hx, rfl⟩ := himg.symm ▸ hy
    rw [hinj.injOn.leftInvOn_invFunOn hx, id_eq, hinj (hfix _ hrim)]

end FloerLinks.EventValues

end
