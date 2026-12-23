import Canon.Bridge.Proofs.Skein.Ribbon.LocalMove
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.MovedPicture

/-!
# Moving a closed graph inside an embedded space

Where an embedded space meets a closed graph of a manifold the graph shows a picture in space. Two
families of maps of space that fix the complement of a compact set, one for the strands and one
for the coupons, move the graph to an isotopic one which shows the moved picture and is unchanged
outside the image of the compact set. The maps only have to be injective and immersive on what the
graph shows.

## Main definitions

* `RibbonSkein.OtherBridge.spacePicture`: the picture that a graph shows in the embedded space.
* `RibbonSkein.OtherBridge.SpaceMove`: the pair of families.

## Main results

* `RibbonSkein.OtherBridge.SpaceMove.exists_isIsotopic`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph ManifoldOrientation
  differential extendById extendById_apply extendById_of_notMem contMDiff_extendById
  tangentMap_extendById tangentMap_extendById_of_notMem)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M}

/-- A decorated point of space moved by the map `f`. -/
def mapPoint (f : (EuclideanSpace ℝ (Fin 3)) → M)
    (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : RibbonPoint κ I M :=
  (tangentMap (𝓡 3) I f d.framed, tangentMap (𝓡 3) I f d.direction, d.colour)

/-- A decorated point of space moved by a map of space. -/
def movePoint (f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (d : RibbonPoint κ (𝓡 3)
    (EuclideanSpace ℝ (Fin 3))) : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (tangentMap (𝓡 3) (𝓡 3) f d.framed, tangentMap (𝓡 3) (𝓡 3) f d.direction, d.colour)

variable (φ) in
/-- The picture that a graph shows in the embedded space `φ`: the decorated points and the coupons
of space that `φ` carries to points and coupons of the graph. -/
def spacePicture (T : ClosedEmbeddedRibbonGraph κ Coupon I M) : SpacePicture κ Coupon :=
  ({d | mapPoint φ d ∈ (RibbonPicture.ofGraph T.1).ribbons},
    {c | (φ ∘ c.1, c.2) ∈ (RibbonPicture.ofGraph T.1).coupons})

variable (φ) in
/-- The points of space at which the graph has strands. -/
def strandSet (T : ClosedEmbeddedRibbonGraph κ Coupon I M) : Set (EuclideanSpace ℝ (Fin 3)) :=
  φ ⁻¹' ⋃ e, T.1.curve e '' T.1.domain e

variable (φ) in
/-- The points of space at which the graph has coupons. -/
def couponSet (T : ClosedEmbeddedRibbonGraph κ Coupon I M) : Set (EuclideanSpace ℝ (Fin 3)) :=
  φ ⁻¹' ⋃ c, T.1.coupon c '' Icc (0 : ℝ × ℝ) 1

/-- Two families of maps of space, fixed outside a compact set, that move the strands and the
coupons of a graph through closed graphs. -/
structure SpaceMove (φ : (EuclideanSpace ℝ (Fin 3)) → M)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) where
  /-- The maps for the strands. -/
  strandFamily : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))
  /-- The maps for the coupons. -/
  couponFamily : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))
  /-- Outside this set nothing moves. -/
  supp : Set (EuclideanSpace ℝ (Fin 3))
  isCompact_supp : IsCompact supp
  smooth_strandFamily : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => strandFamily p.1 p.2
  smooth_couponFamily : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => couponFamily p.1 p.2
  strandFamily_zero : ∀ q, strandFamily 0 q = q
  couponFamily_zero : ∀ q, couponFamily 0 q = q
  strandFamily_of_notMem : ∀ s q, q ∉ supp → strandFamily s q = q
  couponFamily_of_notMem : ∀ s q, q ∉ supp → couponFamily s q = q
  immersed_strand : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ strandSet φ T,
    Injective (fderiv ℝ (strandFamily s) q)
  immersed_coupon : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ couponSet φ T,
    Injective (fderiv ℝ (couponFamily s) q)
  injOn_strand : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (strandFamily s) (strandSet φ T)
  injOn_coupon : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (couponFamily s) (couponSet φ T)
  eq_of_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ strandSet φ T, ∀ q' ∈ couponSet φ T,
    strandFamily s q = couponFamily s q' → q = q'
  agree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q c (p : (T.1.label c).Port),
    φ q = T.1.coupon c ((T.1.label c).portPoint p) →
      strandFamily s q = couponFamily s q ∧ ∀ w : (EuclideanSpace ℝ (Fin 3)),
        ((mfderiv (𝓡 3) I φ q w : E) = differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c)
            ((T.1.label c).portPoint p) (0, 1) ∨
          (mfderiv (𝓡 3) I φ q w : E) = differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c)
            ((T.1.label c).portPoint p) (1, 0)) →
        ∃ a : ℝ, 0 < a ∧ fderiv ℝ (strandFamily s) q w = a • fderiv ℝ (couponFamily s) q w

/-- A map of space read as a map of the manifold carries a moved point to the moved point. -/
theorem mfderiv_extendById [T2Space M] {g : ℝ → (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsPositiveEmbedding o φ) (hC : IsCompact C)
    (hg : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => g p.1 p.2)
    (hgC : ∀ s q, q ∉ C → g s q = q) (s : ℝ)
    (q w : (EuclideanSpace ℝ (Fin 3))) :
    (mfderiv I I (extendById φ (g s)) (φ q) (mfderiv (𝓡 3) I φ q w) : E) =
      mfderiv (𝓡 3) I φ (g s q) (fderiv ℝ (g s) q w) := by
  have h := tangentMap_extendById hφ.2.1 hφ.1 hφ.bijective_mfderiv hg hC hgC s
    (⟨q, w⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
  have h2 := congrArg (fun b : TangentBundle I M => (b.2 : E)) h
  refine Eq.trans h2 ?_
  show (mfderiv (𝓡 3) I φ (g s q) (mfderiv (𝓡 3) (𝓡 3) (g s) q w) : E) = _
  rw [mfderiv_eq_fderiv]
  rfl

namespace SpaceMove

variable {T : ClosedEmbeddedRibbonGraph κ Coupon I M} (m : SpaceMove φ T)

/-- A map of space extended to the manifold takes equal values at two points only if they are the
same or both are in the embedded space. -/
theorem extendById_eq_cases {f g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsPositiveEmbedding o φ) {x y : M}
    (h : extendById φ f x = extendById φ g y) :
    x = y ∨ ∃ q q', x = φ q ∧ y = φ q' ∧ f q = g q' := by
  by_cases hx : x ∈ range φ <;> by_cases hy : y ∈ range φ
  · obtain ⟨q, rfl⟩ := hx
    obtain ⟨q', rfl⟩ := hy
    rw [extendById_apply hφ.1.injective, extendById_apply hφ.1.injective] at h
    exact Or.inr ⟨q, q', rfl, rfl, hφ.1.injective h⟩
  · obtain ⟨q, rfl⟩ := hx
    rw [extendById_apply hφ.1.injective, extendById, extend_apply' _ _ _ hy] at h
    exact absurd ⟨_, h⟩ hy
  · obtain ⟨q', rfl⟩ := hy
    rw [extendById_apply hφ.1.injective, extendById, extend_apply' _ _ _ hx] at h
    exact absurd ⟨_, h.symm⟩ hx
  · rw [extendById, extend_apply' _ _ _ hx, extendById, extend_apply' _ _ _ hy] at h
    exact Or.inl h

/-- The extension of a family is immersive at a point of the manifold when the family is at the
point of space over it. -/
theorem injective_mfderiv_extendById [T2Space M] {g : ℝ → (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsPositiveEmbedding o φ) (hC : IsCompact C)
    (hg : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => g p.1 p.2)
    (hgC : ∀ s q, q ∉ C → g s q = q) (s : ℝ)
    {x : M} (himm : ∀ q, φ q = x → Injective (fderiv ℝ (g s) q)) :
    Injective (mfderiv I I (extendById φ (g s)) x) := by
  by_cases h : x ∈ range φ
  · obtain ⟨q, rfl⟩ := h
    intro a b hab
    obtain ⟨a, rfl⟩ := (hφ.bijective_mfderiv q).2 a
    obtain ⟨b, rfl⟩ := (hφ.bijective_mfderiv q).2 b
    refine congrArg _ (himm q rfl ((hφ.bijective_mfderiv (g s q)).1 ?_))
    exact (mfderiv_extendById hφ hC hg hgC s q a).symm.trans
      ((congrArg (fun v : E => v) hab).trans (mfderiv_extendById hφ hC hg hgC s q b))
  · have hx : x ∉ φ '' C := fun h' => h (image_subset_range φ C h')
    intro a b hab
    have he : ∀ v : E, (tangentMap I I (extendById φ (g s)) (⟨x, v⟩ : TangentBundle I M)) =
        ⟨x, v⟩ := fun v => tangentMap_extendById_of_notMem hφ.1 hC hgC hx
    have ha := congrArg (fun p : TangentBundle I M => (p.2 : E)) (he a)
    have hb := congrArg (fun p : TangentBundle I M => (p.2 : E)) (he b)
    exact ha.symm.trans (hab.trans hb)

/-- The maps of the manifold given by a move of space. -/
def toGraphMove [T2Space M] (hφ : IsPositiveEmbedding o φ) : GraphMove T where
  strandMap s := extendById φ (m.strandFamily s)
  couponMap s := extendById φ (m.couponFamily s)
  strandNhd := univ
  couponNhd := univ
  isOpen_strandNhd := isOpen_univ
  isOpen_couponNhd := isOpen_univ
  curve_mem _ _ _ := trivial
  coupon_mem _ _ _ := trivial
  smooth_strandMap := (contMDiff_extendById hφ.2.1 hφ.1 hφ.bijective_mfderiv
    m.smooth_strandFamily m.isCompact_supp m.strandFamily_of_notMem).contMDiffOn
  smooth_couponMap := (contMDiff_extendById hφ.2.1 hφ.1 hφ.bijective_mfderiv
    m.smooth_couponFamily m.isCompact_supp m.couponFamily_of_notMem).contMDiffOn
  strandMap_zero x _ := by
    by_cases h : x ∈ range φ
    · obtain ⟨q, rfl⟩ := h
      rw [extendById_apply hφ.1.injective, m.strandFamily_zero]
    · exact extend_apply' _ _ _ h
  couponMap_zero x _ := by
    by_cases h : x ∈ range φ
    · obtain ⟨q, rfl⟩ := h
      rw [extendById_apply hφ.1.injective, m.couponFamily_zero]
    · exact extend_apply' _ _ _ h
  immersed_strandMap s hs e t ht :=
    injective_mfderiv_extendById hφ m.isCompact_supp m.smooth_strandFamily
      m.strandFamily_of_notMem s fun q hq => m.immersed_strand s hs q
        (mem_iUnion.2 ⟨e, t, ht, hq.symm⟩)
  immersed_couponMap s hs c p hp :=
    injective_mfderiv_extendById hφ m.isCompact_supp m.smooth_couponFamily
      m.couponFamily_of_notMem s fun q hq => m.immersed_coupon s hs q
        (mem_iUnion.2 ⟨c, p, hp, hq.symm⟩)
  injOn_strandMap s hs x hx y hy h := by
    rcases extendById_eq_cases hφ h with h' | ⟨q, q', rfl, rfl, h'⟩
    exacts [h', congrArg φ (m.injOn_strand s hs hx hy h')]
  injOn_couponMap s hs x hx y hy h := by
    rcases extendById_eq_cases hφ h with h' | ⟨q, q', rfl, rfl, h'⟩
    exacts [h', congrArg φ (m.injOn_coupon s hs hx hy h')]
  eq_of_eq s hs e t ht c p hp h := by
    rcases extendById_eq_cases hφ h with h | ⟨q, q', hq, hq', h⟩
    · exact h
    · have := m.eq_of_eq s hs q (mem_iUnion.2 ⟨e, t, ht, hq⟩) q' (mem_iUnion.2 ⟨c, p, hp, hq'⟩) h
      rw [hq, hq', this]
  agree s hs c p := by
    set x := T.1.coupon c ((T.1.label c).portPoint p) with hx
    by_cases h : x ∈ range φ
    · obtain ⟨q, hq⟩ := h
      obtain ⟨h1, h2⟩ := m.agree s hs q c p hq
      have key : ∀ v : E, (∀ w : (EuclideanSpace ℝ (Fin 3)), (mfderiv (𝓡 3) I φ q w : E) = v →
          ∃ a : ℝ, 0 < a ∧ fderiv ℝ (m.strandFamily s) q w =
            a • fderiv ℝ (m.couponFamily s) q w) →
          ∃ a : ℝ, 0 < a ∧
            (mfderiv I I (extendById φ (m.strandFamily s)) x v : E) =
              a • (mfderiv I I (extendById φ (m.couponFamily s)) x v : E) := fun v hv => by
        obtain ⟨w, rfl⟩ := (hφ.bijective_mfderiv q).2 v
        obtain ⟨a, ha, he⟩ := hv w rfl
        rw [← hq]
        refine ⟨a, ha, (mfderiv_extendById hφ m.isCompact_supp m.smooth_strandFamily
          m.strandFamily_of_notMem s q w).trans ?_⟩
        refine Eq.trans ?_ (congrArg (a • ·) (mfderiv_extendById hφ m.isCompact_supp
          m.smooth_couponFamily m.couponFamily_of_notMem s q w)).symm
        rw [he, h1]
        exact map_smul _ _ _
      refine ⟨?_, ?_⟩
      · rw [← hq, extendById_apply hφ.1.injective, extendById_apply hφ.1.injective, h1]
      · obtain ⟨a, ha, ha'⟩ := key (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c)
          ((T.1.label c).portPoint p) (0, 1)) fun w hw => h2 w (Or.inl hw)
        obtain ⟨b, hb, hb'⟩ := key (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon c)
          ((T.1.label c).portPoint p) (1, 0)) fun w hw => h2 w (Or.inr hw)
        exact ⟨a, b, ha, hb, ha', hb'⟩
    · have hx' : x ∉ φ '' m.supp := fun h' => h (image_subset_range φ _ h')
      have e1 : ∀ v : E, (mfderiv I I (extendById φ (m.strandFamily s)) x v : E) = v := fun v =>
        congrArg (fun b : TangentBundle I M => (b.2 : E))
          (tangentMap_extendById_of_notMem (s := s) (p := ⟨x, v⟩) hφ.1 m.isCompact_supp
            m.strandFamily_of_notMem hx')
      have e2 : ∀ v : E, (mfderiv I I (extendById φ (m.couponFamily s)) x v : E) = v := fun v =>
        congrArg (fun b : TangentBundle I M => (b.2 : E))
          (tangentMap_extendById_of_notMem (s := s) (p := ⟨x, v⟩) hφ.1 m.isCompact_supp
            m.couponFamily_of_notMem hx')
      refine ⟨(extend_apply' _ _ _ h).trans (extend_apply' _ _ _ h).symm, 1, 1, one_pos, one_pos,
        ?_, ?_⟩ <;> exact (e1 _).trans
            ((one_smul ℝ _).symm.trans (congrArg ((1 : ℝ) • ·) (e2 _).symm))

/-- What a graph moved by the move shows in space. -/
def movedPicture : SpacePicture κ Coupon :=
  (movePoint (m.strandFamily 1) '' (spacePicture φ T).ribbons,
    (fun c => (m.couponFamily 1 ∘ c.1, c.2)) '' (spacePicture φ T).coupons)

/-- The extension to the manifold of a moved point is the extended map at the point. -/
theorem mapPoint_movePoint [T2Space M] {g : ℝ → (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsPositiveEmbedding o φ) (hC : IsCompact C)
    (hg : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => g p.1 p.2)
    (hgC : ∀ s q, q ∉ C → g s q = q) (s : ℝ)
    (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    (mapPoint φ (movePoint (g s) d) : RibbonPoint κ I M) =
      (tangentMap I I (extendById φ (g s)) (mapPoint φ d).framed,
        tangentMap I I (extendById φ (g s)) (mapPoint φ d).direction, d.colour) :=
  Prod.ext (tangentMap_extendById hφ.2.1 hφ.1 hφ.bijective_mfderiv hg hC hgC s d.framed).symm
    (Prod.ext (tangentMap_extendById hφ.2.1 hφ.1 hφ.bijective_mfderiv hg hC hgC s
      d.direction).symm rfl)

/-- **Moving inside an embedded space**: the moved graph is isotopic to the graph, shows the moved
picture in space and is unchanged away from the support. -/
theorem exists_isIsotopic [T2Space M] (hφ : IsPositiveEmbedding o φ) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, T.IsIsotopic T' ∧
      spacePicture φ T' = m.movedPicture ∧
      RibbonPicture.ofGraph T'.1 = (m.toGraphMove hφ).movedPicture := by
  obtain ⟨T', hiso, hpic⟩ := (m.toGraphMove hφ).exists_isIsotopic
  refine ⟨T', hiso, ?_, hpic⟩
  have hinjT : ∀ b b' : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      tangentMap (𝓡 3) I φ b = tangentMap (𝓡 3) I φ b' → b = b' := fun b b' h => by
    have h1 : b.proj = b'.proj :=
      hφ.1.injective (congrArg Bundle.TotalSpace.proj h)
    obtain ⟨x, v⟩ := b
    obtain ⟨x', v'⟩ := b'
    dsimp only at h1
    subst h1
    exact congrArg (Bundle.TotalSpace.mk x) ((hφ.bijective_mfderiv x).1
      (eq_of_heq (Bundle.TotalSpace.mk.inj h).2))
  have hsurj : ∀ b : TangentBundle I M, b.proj ∈ range φ →
      ∃ b₀ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)), tangentMap (𝓡 3) I φ b₀ = b :=
          fun b hb => by
    obtain ⟨q, hq⟩ := hb
    obtain ⟨x, v⟩ := b
    dsimp only at hq
    subst hq
    obtain ⟨w, rfl⟩ := (hφ.bijective_mfderiv q).2 v
    exact ⟨⟨q, w⟩, rfl⟩
  have hrange : ∀ (f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (x : M),
      extendById φ f x ∈ range φ → x ∈ range φ :=
    fun f x h => by
      by_contra hx
      rw [show extendById φ f x = x from extend_apply' _ _ _ hx] at h
      exact hx h
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, ?_⟩) (Set.ext fun c => ⟨fun hc => ?_, ?_⟩)
  · change mapPoint φ d ∈ (RibbonPicture.ofGraph T'.1).ribbons at hd
    rw [hpic] at hd
    obtain ⟨d₀, hd₀, he⟩ := hd
    have hdir : d₀.direction.proj = d₀.framed.proj :=
      RibbonPicture.direction_proj T.1 d₀ hd₀
    obtain ⟨bf, hbf⟩ := hsurj d₀.framed (hrange (m.strandFamily 1) _
      ⟨d.framed.proj, (congrArg (fun e : RibbonPoint κ I M => e.framed.proj) he).symm⟩)
    obtain ⟨bd, hbd⟩ := hsurj d₀.direction (hrange (m.strandFamily 1) _
      ⟨d.direction.proj, (congrArg (fun e : RibbonPoint κ I M => e.direction.proj) he).symm⟩)
    refine ⟨(bf, bd, d₀.colour), ?_, ?_⟩
    · show ((tangentMap (𝓡 3) I φ bf, tangentMap (𝓡 3) I φ bd, d₀.colour) : RibbonPoint κ I M) ∈
        (RibbonPicture.ofGraph T.1).ribbons
      rw [hbf, hbd]
      exact hd₀
    · have h := mapPoint_movePoint (κ := κ) hφ m.isCompact_supp m.smooth_strandFamily
        m.strandFamily_of_notMem 1 (bf, bd, d₀.colour)
      have h' : (mapPoint φ (movePoint (m.strandFamily 1) (bf, bd, d₀.colour)) :
          RibbonPoint κ I M) = mapPoint φ d := by
        refine h.trans (Eq.trans ?_ he)
        show (tangentMap I I _ (tangentMap (𝓡 3) I φ bf), tangentMap I I _
          (tangentMap (𝓡 3) I φ bd), d₀.colour) = _
        rw [hbf, hbd]
        rfl
      exact Prod.ext (hinjT _ _ (congrArg Prod.fst h')) (Prod.ext
        (hinjT _ _ (congrArg (fun e : RibbonPoint κ I M => e.2.1) h'))
        (congrArg (fun e : RibbonPoint κ I M => e.2.2) h'))
  · rintro ⟨d₀, hd₀, rfl⟩
    show mapPoint φ (movePoint (m.strandFamily 1) d₀) ∈ (RibbonPicture.ofGraph T'.1).ribbons
    rw [hpic, mapPoint_movePoint hφ m.isCompact_supp m.smooth_strandFamily
      m.strandFamily_of_notMem 1 d₀]
    exact ⟨mapPoint φ d₀, hd₀, rfl⟩
  · change (φ ∘ c.1, c.2) ∈ (RibbonPicture.ofGraph T'.1).coupons at hc
    rw [hpic] at hc
    obtain ⟨c₀, hc₀, he⟩ := hc
    have hpt : ∀ p, extendById φ (m.couponFamily 1) (c₀.1 p) = φ (c.1 p) := fun p =>
      congrFun (congrArg Prod.fst he) p
    choose q hq using fun p => hrange (m.couponFamily 1) (c₀.1 p) ⟨c.1 p, (hpt p).symm⟩
    refine ⟨(q, c₀.2), ?_, ?_⟩
    · show (φ ∘ q, c₀.2) ∈ (RibbonPicture.ofGraph T.1).coupons
      rw [show φ ∘ q = c₀.1 from funext hq]
      exact hc₀
    · refine Prod.ext (funext fun p => hφ.1.injective ?_) (congrArg Prod.snd he :)
      have := hpt p
      rwa [← hq p, extendById_apply hφ.1.injective] at this
  · rintro ⟨c₀, hc₀, rfl⟩
    show (φ ∘ (m.couponFamily 1 ∘ c₀.1), c₀.2) ∈ (RibbonPicture.ofGraph T'.1).coupons
    rw [hpic]
    exact ⟨(φ ∘ c₀.1, c₀.2), hc₀,
      Prod.ext (funext fun p => extendById_apply hφ.1.injective _ _) rfl⟩

end SpaceMove

end RibbonSkein.OtherBridge
