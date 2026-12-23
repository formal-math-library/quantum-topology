import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Bridge.Proofs.Skein.Ribbon.StraightWord

/-!
# Moves inside a region of the embedded space

A move of a graph whose maps carry the parts of the graph in a closed region into the region, and
fix everything outside it, changes nothing outside the image of the region. Its picture in the
region is the moved picture.

## Main results

* `RibbonSkein.OtherBridge.SpaceMove.exists_isMovedIn`: the moved graph and its picture.
* `RibbonSkein.OtherBridge.planeDet_movePoint`: the turning of a moved framing.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation extendById extendById_apply
  tangentMap_extendById_of_notMem)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding coord)
open Canon.Skein.RibbonExamples (Space)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Maps that are equal near the point move it alike. -/
theorem movePoint_congr {f g : Space → Space} {d : RibbonPoint κ (𝓡 3) Space}
    (h : f =ᶠ[𝓝 d.framed.proj] g) (hd : d.direction.proj = d.framed.proj) :
    movePoint f d = movePoint g d := by
  have key : ∀ b : TangentBundle (𝓡 3) Space, b.proj = d.framed.proj →
      tangentMap (𝓡 3) (𝓡 3) f b = tangentMap (𝓡 3) (𝓡 3) g b := fun b hb => by
    have h' : f =ᶠ[𝓝 b.proj] g := hb ▸ h
    exact Bundle.TotalSpace.ext h'.self_of_nhds
      (heq_of_eq (congrFun (congrArg DFunLike.coe h'.mfderiv_eq) b.2))
  exact Prod.ext (key _ rfl) (Prod.ext (key _ hd) rfl)

/-- The identity moves no point. -/
theorem movePoint_id (d : RibbonPoint κ (𝓡 3) Space) : movePoint id d = d := by
  show (tangentMap (𝓡 3) (𝓡 3) id d.framed, tangentMap (𝓡 3) (𝓡 3) id d.direction, d.colour) = d
  rw [tangentMap_id]
  rfl

/-- A coordinate of a moved vector. -/
theorem coord_tangentMap (F : Space → Space) (b : TangentBundle (𝓡 3) Space) (i : Fin 3) :
    coord i (tangentMap (𝓡 3) (𝓡 3) F b) = fderiv ℝ F b.proj (b.2 : Space) i := by
  show EuclideanSpace.proj (𝕜 := ℝ) i (mfderiv (𝓡 3) (𝓡 3) F b.proj b.2 : Space) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- A map whose derivative is triangular in the plane of the drawing changes how the framing turns
the direction only by the product of its two factors. -/
theorem planeDet_movePoint {F : Space → Space} {d : RibbonPoint κ (𝓡 3) Space} {a b c e : ℝ}
    (hd : d.direction.proj = d.framed.proj)
    (h : ∀ v : Space, fderiv ℝ F d.framed.proj v 0 = a * v 0 + b * v 1 ∧
      fderiv ℝ F d.framed.proj v 1 = e * v 0 + c * v 1) :
    planeDet (movePoint F d) = (a * c - b * e) * planeDet d := by
  obtain ⟨⟨p, f⟩, ⟨p', v⟩, k⟩ := d
  obtain rfl : p' = p := hd
  show coord 0 (tangentMap (𝓡 3) (𝓡 3) F ⟨p', v⟩) * coord 1 (tangentMap (𝓡 3) (𝓡 3) F ⟨p', f⟩) -
      coord 1 (tangentMap (𝓡 3) (𝓡 3) F ⟨p', v⟩) * coord 0 (tangentMap (𝓡 3) (𝓡 3) F ⟨p', f⟩) =
    (a * c - b * e) * ((show Space from v) 0 * (show Space from f) 1 -
      (show Space from v) 1 * (show Space from f) 0)
  simp only [coord_tangentMap]
  rw [(h v).1, (h v).2, (h f).1, (h f).2]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- **Moving inside a region.** A move that fixes what is outside the closed set `C` and carries
what the graph has in `C` into `C` gives a graph moved in `C` whose picture in `C` is the moved
picture. -/
theorem SpaceMove.exists_isMovedIn [T2Space M] (m : SpaceMove φ T) (hφ : IsPositiveEmbedding o φ)
    {C : Set Space} (hC : m.supp ⊆ C)
    (hstr : ∀ q ∈ strandSet φ T, q ∈ C → m.strandFamily 1 q ∈ C)
    (hcpn : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' C) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∃ q ∈ C, T.1.coupon c p = φ q ∧ m.couponFamily 1 q ∈ C) :
    ∃ T', IsMovedIn φ C T T' ∧ spacePicture φ T' = m.movedPicture ∧
      (spacePicture φ T').restrict C =
        (movePoint (m.strandFamily 1) '' ((spacePicture φ T).restrict C).ribbons,
          (fun c => (m.couponFamily 1 ∘ c.1, c.2)) '' ((spacePicture φ T).restrict C).coupons) := by
  obtain ⟨T', hiso, hpic, hall⟩ := m.exists_isIsotopic hφ
  have hsupp : ∀ x, x ∉ φ '' C → x ∉ φ '' m.supp := fun x h h' => h (image_mono hC h')
  have hfix : ∀ x, x ∉ φ '' C → ∀ v : E,
      tangentMap I I (extendById φ (m.strandFamily 1)) (⟨x, v⟩ : TangentBundle I M) = ⟨x, v⟩ :=
    fun x h v => tangentMap_extendById_of_notMem hφ.1 m.isCompact_supp m.strandFamily_of_notMem
      (hsupp x h)
  have hfixc : ∀ x, x ∉ φ '' C → extendById φ (m.couponFamily 1) x = x := fun x h => by
    by_cases hx : x ∈ range φ
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply hφ.1.injective,
        m.couponFamily_of_notMem 1 q fun hq => hsupp _ h ⟨q, hq, rfl⟩]
    · exact extend_apply' _ _ _ hx
  refine ⟨T', ⟨hiso, ?_⟩, hpic, ?_⟩
  · rw [hall]
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
    · rintro ⟨⟨d₀, hd₀, rfl⟩, hd⟩
      have hdir : d₀.direction.proj = d₀.framed.proj := RibbonPicture.direction_proj T.1 d₀ hd₀
      have h : d₀.framed.proj ∉ φ '' C := by
        rintro ⟨q, hq, he⟩
        obtain ⟨e, t, ht, r, -, rfl⟩ := hd₀
        refine hd ?_
        show extendById φ (m.strandFamily 1) (T.1.curve e t) ∈ φ '' C
        rw [show T.1.curve e t = φ q from he.symm, extendById_apply hφ.1.injective]
        exact ⟨_, hstr q (mem_iUnion.2 ⟨e, t, ht, he.symm⟩) hq, rfl⟩
      have e : ((tangentMap I I (extendById φ (m.strandFamily 1)) d₀.framed,
          tangentMap I I (extendById φ (m.strandFamily 1)) d₀.direction, d₀.colour) :
            RibbonPoint κ I M) = d₀ :=
        Prod.ext (hfix _ h _) (Prod.ext (hfix _ (hdir.symm ▸ h) _) rfl)
      exact (congrArg (· ∈ ((RibbonPicture.ofGraph T.1).restrict (φ '' C)ᶜ).ribbons) e).mpr
        ⟨hd₀, h⟩
    · rintro ⟨hd, h⟩
      have hdir : d.direction.proj = d.framed.proj := RibbonPicture.direction_proj T.1 d hd
      exact ⟨⟨d, hd, Prod.ext (hfix _ h _) (Prod.ext (hfix _ (hdir.symm ▸ h) _) rfl)⟩, h⟩
    · rintro ⟨⟨c₀, ⟨i, rfl⟩, rfl⟩, p, hp⟩
      have h : ∀ p' : Icc (0 : ℝ × ℝ) 1, T.1.coupon i p' ∉ φ '' C := fun p' hp' => by
        obtain ⟨q, -, he, hq'⟩ := hcpn i ⟨p', p'.2, hp'⟩ p p.2
        refine hp ?_
        show extendById φ (m.couponFamily 1) (T.1.coupon i p) ∈ φ '' C
        rw [he, extendById_apply hφ.1.injective]
        exact ⟨_, hq', rfl⟩
      refine ⟨⟨i, Prod.ext (funext fun p' => (hfixc _ (h p')).symm) rfl⟩, p, ?_⟩
      show extendById φ (m.couponFamily 1) (T.1.coupon i p) ∉ φ '' C
      rw [hfixc _ (h p)]
      exact h p
    · rintro ⟨⟨i, rfl⟩, p, hp⟩
      have h : ∀ p' : Icc (0 : ℝ × ℝ) 1, T.1.coupon i p' ∉ φ '' C := fun p' hp' => by
        obtain ⟨q, hq, he, -⟩ := hcpn i ⟨p', p'.2, hp'⟩ p p.2
        exact hp ⟨q, hq, he.symm⟩
      exact ⟨⟨_, ⟨i, rfl⟩, Prod.ext (funext fun p' => hfixc _ (h p')) rfl⟩, p, hp⟩
  rw [hpic]
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨⟨d₀, hd₀, rfl⟩, hd⟩
    refine ⟨d₀, ⟨hd₀, by_contra fun h => h ?_⟩, rfl⟩
    have hd' : m.strandFamily 1 d₀.framed.proj ∈ C := hd
    rwa [m.strandFamily_of_notMem 1 _ fun hs => h (hC hs)] at hd'
  · rintro ⟨d₀, ⟨hd₀, hq⟩, rfl⟩
    refine ⟨⟨d₀, hd₀, rfl⟩, hstr _ ?_ hq⟩
    rw [← ribbonSet_spacePicture hφ]
    exact ⟨d₀, hd₀, rfl⟩
  · rintro ⟨⟨c₀, hc₀, rfl⟩, p, hp⟩
    refine ⟨c₀, ⟨hc₀, p, by_contra fun h => h ?_⟩, rfl⟩
    have hp' : m.couponFamily 1 (c₀.1 p) ∈ C := hp
    rwa [m.couponFamily_of_notMem 1 _ fun hs => h (hC hs)] at hp'
  · rintro ⟨c₀, ⟨hc₀, p, hp⟩, rfl⟩
    refine ⟨⟨c₀, hc₀, rfl⟩, p, ?_⟩
    obtain ⟨i, hi⟩ := hc₀
    have hi' : ∀ p' : Icc (0 : ℝ × ℝ) 1, T.1.coupon i p' = φ (c₀.1 p') := fun p' =>
      congrFun (congrArg Prod.fst hi) p'
    obtain ⟨q, -, he, hq'⟩ := hcpn i ⟨p, p.2, hi' p ▸ ⟨_, hp, rfl⟩⟩ p p.2
    show m.couponFamily 1 (c₀.1 p) ∈ C
    rwa [show c₀.1 p = q from hφ.1.injective ((hi' p).symm.trans he)]

end RibbonSkein.OtherBridge
