/-
The dual graphs of copies of a model ball as drawings in one column.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Graph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.InnerFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementRegular

/-!
# Copies of a model ball as drawings in one column

Made regular by one isotopy, the systems that contain the copies of a model ball have dual graphs
that consist of one common figure and the drawings of the model in one column: the form in which
the substitution of drawings is applied.

## Main results

* `DefectTQFT.ModelBall.Placement.exists_column`: the isotopy, the column and the common figure.
-/

open Set Function Filter Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB DGGPR DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C]

section Figures

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The image in a manifold of coloured points and squares of space with their tangents. -/
def pushFigure (φ : ℝ × ℝ × ℝ → X)
    (G : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) × Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)) :
    BordismFigure C X :=
  ((fun z => pushPoint φ (z.1, z.2.1, z.2.2.1, z.2.2.2)) '' G.1,
    {w | ∃ w₀ ∈ G.2, w.2 = w₀.2 ∧ IsSameCoupon (φ ∘ w₀.1) w.1})

theorem pushFigure_sup (φ : ℝ × ℝ × ℝ → X)
    (G H : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) × Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)) :
    pushFigure φ (G ⊔ H) = pushFigure φ G ⊔ pushFigure φ H := by
  refine Prod.ext (image_union _ _ _) (Set.ext fun w => ?_)
  exact ⟨fun ⟨w₀, h, h'⟩ => h.imp (fun h => ⟨w₀, h, h'⟩) fun h => ⟨w₀, h, h'⟩,
    fun h => h.elim (fun ⟨w₀, h, h'⟩ => ⟨w₀, Or.inl h, h'⟩) fun ⟨w₀, h, h'⟩ => ⟨w₀, Or.inr h, h'⟩⟩

/-- The image of the image of a figure is the image under the composite. -/
theorem pushFigure_image (φ : ℝ × ℝ × ℝ → X) (ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure C)
    (h : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (ψ z.1) ∧
      DifferentiableAt ℝ ψ z.1) :
    pushFigure φ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) ψ F) =
      Figure.image (𝓡∂ (2 + 1)) (φ ∘ ψ) F := by
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · show _ '' ((fun z => _) '' F.1) = _ '' F.1
    rw [image_image]
    exact image_congr fun z hz => figurePoint_ext rfl
      (mfderiv_comp_apply z.1 (h z hz).1 (h z hz).2.mdifferentiableAt _).symm
      (mfderiv_comp_apply z.1 (h z hz).1 (h z hz).2.mdifferentiableAt _).symm _
  · constructor
    · rintro ⟨w₁, ⟨w₀, hw₀, he, hs⟩, he', hs'⟩
      exact ⟨w₀, hw₀, he'.trans he, (hs.comp_left φ).trans hs'⟩
    · rintro ⟨w₀, hw₀, he, hs⟩
      exact ⟨(ψ ∘ w₀.1, w₀.2), ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩, he, hs⟩

/-- The image of a figure carried by a map of space is the image under the composite. -/
theorem image_figureMap (φ : ℝ × ℝ × ℝ → X) (ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure C)
    (h : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (ψ z.1) ∧
      DifferentiableAt ℝ ψ z.1) :
    Figure.image (𝓡∂ (2 + 1)) φ (Figure.map ψ F) = Figure.image (𝓡∂ (2 + 1)) (φ ∘ ψ) F := by
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · show _ '' ((fun z => _) '' F.1) = _ '' F.1
    rw [image_image]
    exact image_congr fun z hz => figurePoint_ext rfl
      (mfderiv_comp_apply_of_eq rfl (h z hz).1 (h z hz).2 _).symm
      (mfderiv_comp_apply_of_eq rfl (h z hz).1 (h z hz).2 _).symm _
  · constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, h'⟩
      exact ⟨w₀, hw₀, h'⟩
    · rintro ⟨w₀, hw₀, h'⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, h'⟩

theorem image_sup (φ : ℝ × ℝ × ℝ → X) (F G : Figure C) :
    Figure.image (𝓡∂ (2 + 1)) φ (F ⊔ G) =
      Figure.image (𝓡∂ (2 + 1)) φ F ⊔ Figure.image (𝓡∂ (2 + 1)) φ G := by
  refine Prod.ext (image_union _ _ _) (Set.ext fun w => ?_)
  exact ⟨fun ⟨w₀, h, h'⟩ => h.imp (fun h => ⟨w₀, h, h'⟩) fun h => ⟨w₀, h, h'⟩,
    fun h => h.elim (fun ⟨w₀, h, h'⟩ => ⟨w₀, Or.inl h, h'⟩) fun ⟨w₀, h, h'⟩ => ⟨w₀, Or.inr h, h'⟩⟩

theorem image_iSup {κ : Sort w} (φ : ℝ × ℝ × ℝ → X) (F : κ → Figure C) :
    Figure.image (𝓡∂ (2 + 1)) φ (⨆ k, F k) = ⨆ k, Figure.image (𝓡∂ (2 + 1)) φ (F k) := by
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · rw [Prod.fst_iSup]
    show _ '' (⨆ k, F k).1 = _
    rw [Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
    rfl
  · rw [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion]
    constructor
    · rintro ⟨w₀, h, h'⟩
      rw [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at h
      exact h.elim fun k hk => ⟨k, w₀, hk, h'⟩
    · rintro ⟨k, w₀, h, h'⟩
      exact ⟨w₀, (le_iSup F k).2 h, h'⟩

/-- The image of a crossing depends only on the germ at its point. -/
theorem image_crossFigure_congr {φ ψ : ℝ × ℝ × ℝ → X} (h : φ =ᶠ[𝓝 0] ψ) (col : C) :
    Figure.image (𝓡∂ (2 + 1)) φ (DualModel.crossFigure col) =
      Figure.image (𝓡∂ (2 + 1)) ψ (DualModel.crossFigure col) := by
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · obtain ⟨a, -, b, -, c, rfl⟩ := hz
    exact figurePoint_ext h.self_of_nhds (DFunLike.congr_fun h.mfderiv_eq _)
      (DFunLike.congr_fun h.mfderiv_eq _) _
  · simp [Figure.image, DualModel.crossFigure]

end Figures

namespace ModelBall.Placement

open TetraSystem

variable [MonoidalCategory C] [RightRigidCategory C] {ι : Type} {n : ℕ} {M : ModelBall C ι n}
  {m : ℕ}

section Space

/-- The coloured dual graph of a model lies in the interior of the ball. -/
theorem spaceFigure_mem_interior (M : ModelBall C ι n) (i : ι) :
    (∀ z ∈ (M.data i).spaceFigure.1, z.1 ∈ interior M.space) ∧
      ∀ w ∈ (M.data i).spaceFigure.2, ∀ q, w.1 q ∈ interior M.space := by
  simp only [DualData.spaceFigure, Prod.fst_sup, Prod.snd_sup, Prod.fst_iSup, Prod.snd_iSup,
    sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro z (⟨t, _, ⟨j, s, hs, _, _, _, _, _, rfl⟩, rfl⟩ | ⟨a, b, h, _, ⟨_, _, _, _, _, rfl⟩, rfl⟩)
    · exact ((M.system i).spaceChart_mem_interior_iff t
        (leg_mem_openStar j (Ico_subset_Icc_self hs)).1).2
        fun l hl => absurd hl (DualModel.leg_mem_openTetrahedron j hs l).ne'
    · exact spaceSew_mem_interior h.1 (mem_ball_self (by norm_num))
  · rintro w (⟨t, _, hw, rfl⟩ | ⟨a, b, h, _, hw, rfl⟩) q
    · simp only [DualModel.pieceFigure, mem_singleton_iff] at hw
      subst hw
      have hq : ((q : ℝ × ℝ).1, if (M.system i).positive t then (q : ℝ × ℝ).2
          else 1 - (q : ℝ × ℝ).2) ∈ unitSquare := by
        obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := q.2
        refine ⟨⟨h₁, h₂⟩, ?_⟩
        split <;> constructor <;> simp only <;> linarith
      have ho := DualModel.square_mem_openTetrahedron hq
      exact ((M.system i).spaceChart_mem_interior_iff t
        (DualModel.openTetrahedron_subset_openStar ho)).2 fun l hl => absurd hl (ho l).ne'
    · exact absurd hw (notMem_empty _)

end Space

variable {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  (P : M.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m)

/-- The colours of a system that contains a copy, on the system carried by a homeomorphism. -/
def mapData (h : V.carrier ≃ₜ V.carrier)
    (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier) (i : ι) :
    ((P.system i).map h hB).DualData C :=
  { P.data i with }

/-- The part of the dual graph outside the copy, with the crossings of the placed faces. -/
def outerFigure (h : V.carrier ≃ₜ V.carrier)
    (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier) (i : ι) :
    BordismFigure C V.carrier :=
  (⨆ x : Fin m, Figure.image (𝓡∂ (2 + 1)) (((P.system i).map h hB).chart (P.outside i x))
      (DualModel.pieceFigure ((P.system i).positive (P.outside i x))
        (fun j => (P.data i).obj (P.outside i x, j))
        (Arrow.mk ((P.data i).coupon (P.outside i x))))) ⊔
    ⨆ (x) (y) (_ : P.glue x = some y ∧ (P.system i).outgoing (P.place i x) = true),
      Figure.image (𝓡∂ (2 + 1)) (((P.system i).map h hB).sew (P.place i x) (P.place i y))
        (DualModel.crossFigure ((P.data i).obj (P.place i x)))

theorem outerFigure_eq (h : V.carrier ≃ₜ V.carrier)
    (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier) (i i' : ι) :
    P.outerFigure h hB i = P.outerFigure h hB i' := by
  refine congrArg₂ (· ⊔ ·) (iSup_congr fun x => ?_) (iSup_congr fun x => iSup_congr fun y => ?_)
  · rw [P.positive_outside i i', P.coupon_outside i i',
      funext fun j => P.obj_outside i i' x j]
    congr 1
    exact funext fun p => ((P.system i).chart_map h hB _ p).trans
      ((congrArg h (congrFun (P.chart_outside i i' x) p)).trans
        ((P.system i').chart_map h hB _ p).symm)
  · rw [P.outgoing_place i i', P.obj_place i i']
    refine iSup_congr fun _ => image_crossFigure_congr ?_ _
    filter_upwards [P.eventually_sew_place i i' x y] with w hw
    exact ((P.system i).sew_map h hB _ _ w).trans ((congrArg h hw).trans
      ((P.system i').sew_map h hB _ _ w).symm)

variable {h : V.carrier ≃ₜ V.carrier}
  {hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}

theorem chart_map_inner (i : ι) (s : Fin (M.system i).card) :
    ((P.system i).map h hB).chart (P.inner i s) = (h ∘ P.carry) ∘ (M.system i).spaceChart s :=
  funext fun p =>
    ((P.system i).chart_map h hB _ p).trans (congrArg h (congrFun (P.chart_inner i s) p))

theorem sew_map_inner (i : ι) (a b : Fin (M.system i).card × Fin 4) :
    ((P.system i).map h hB).sew (P.inner i a.1, a.2) (P.inner i b.1, b.2) =
      (h ∘ P.carry) ∘ (M.system i).spaceSew a b :=
  funext fun w =>
    ((P.system i).sew_map h hB _ _ w).trans (congrArg h (congrFun (P.sew_inner i a b) w))

/-- Along a piece of the model the carried copy is differentiable. -/
theorem mdifferentiableAt_carry_piece {i : ι} (hr : ((P.system i).map h hB).IsRegular)
    (s : Fin (M.system i).card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (h ∘ P.carry)
      ((M.system i).spaceChart s p) :=
  (((M.isInnerRegular i).isLocalDiffeomorphAt_spaceChart s hp).of_comp_right
    (P.chart_map_inner i s ▸ (hr.chart_regular (P.inner i s) p hp).1)).mdifferentiableAt (by simp)

/-- At a crossing of the model the carried copy is differentiable. -/
theorem mdifferentiableAt_carry_cross {i : ι} (hr : ((P.system i).map h hB).IsRegular)
    {a b : Fin (M.system i).card × Fin 4} (hab : (M.system i).mate a = some b) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (h ∘ P.carry)
      ((M.system i).spaceSew a b 0) :=
  (((M.isInnerRegular i).isLocalDiffeomorphAt_spaceSew hab).of_comp_right
    (P.sew_map_inner i a b ▸ hr.sew_regular _ _ (P.mate_inner i a b hab))).mdifferentiableAt
      (by simp)

/-- **The dual graph piece by piece**: the outer part and the dual graph of the model carried by
the copy. -/
theorem innerFigure_map_eq (hr : ∀ i, ((P.system i).map h hB).IsRegular) (i : ι) :
    (P.mapData h hB i).innerFigure = P.outerFigure h hB i ⊔
      Figure.image (𝓡∂ (2 + 1)) (h ∘ P.carry) (M.data i).spaceFigure := by
  have hout : ∀ a : Fin (M.system i).card × Fin 4,
      (P.system i).outgoing (P.inner i a.1, a.2) = (M.system i).outgoing a :=
    fun a => by simp [TetraSystem.outgoing, P.positive_inner]
  have e₁ : ∀ s, Figure.image (𝓡∂ (2 + 1)) (h ∘ P.carry)
      (Figure.map ((M.system i).spaceChart s) (DualModel.pieceFigure ((M.system i).positive s)
        (fun j => (M.data i).obj (s, j)) (Arrow.mk ((M.data i).coupon s)))) =
      Figure.image (𝓡∂ (2 + 1)) (((P.system i).map h hB).chart (P.inner i s))
        (DualModel.pieceFigure ((P.system i).positive (P.inner i s))
          (fun j => (P.data i).obj (P.inner i s, j))
          (Arrow.mk ((P.data i).coupon (P.inner i s)))) := fun s => by
    rw [P.chart_map_inner, P.positive_inner, P.coupon_inner, funext fun j => P.obj_inner i s j]
    refine image_figureMap _ _ _ ?_
    rintro _ ⟨j, t, ht, _, _, _, _, _, rfl⟩
    exact ⟨P.mdifferentiableAt_carry_piece (hr i) s (leg_mem_regularSet j ht),
      (((M.isInnerRegular i).isLocalDiffeomorphAt_spaceChart s
        (leg_mem_regularSet j ht)).mdifferentiableAt (by simp)).differentiableAt⟩
  have e₂ : ∀ a b, (M.system i).mate a = some b → Figure.image (𝓡∂ (2 + 1)) (h ∘ P.carry)
      (Figure.map ((M.system i).spaceSew a b) (DualModel.crossFigure ((M.data i).obj a))) =
      Figure.image (𝓡∂ (2 + 1))
        (((P.system i).map h hB).sew (P.inner i a.1, a.2) (P.inner i b.1, b.2))
        (DualModel.crossFigure ((P.data i).obj (P.inner i a.1, a.2))) := fun a b hab => by
    rw [P.sew_map_inner, P.obj_inner]
    refine image_figureMap _ _ _ ?_
    rintro _ ⟨_, _, _, _, _, rfl⟩
    exact ⟨P.mdifferentiableAt_carry_cross (hr i) hab,
      (((M.isInnerRegular i).isLocalDiffeomorphAt_spaceSew hab).mdifferentiableAt
        (by simp)).differentiableAt⟩
  simp only [DualData.spaceFigure, DualData.innerFigure, outerFigure, image_sup, image_iSup]
  refine le_antisymm (sup_le (iSup_le fun t => ?_) (iSup₂_le fun a b => iSup_le fun hab => ?_))
    (sup_le (sup_le (iSup_le fun x => ?_) (iSup₂_le fun x y => iSup_le fun hxy => ?_))
      (sup_le (iSup_le fun s => ?_) (iSup₂_le fun a b => iSup_le fun hab => ?_)))
  · rcases P.exists_inner_or_outside i t with ⟨s, rfl⟩ | ⟨x, rfl⟩
    · exact le_sup_of_le_right (le_sup_of_le_left (le_iSup_of_le s (e₁ s).ge))
    · exact le_sup_of_le_left (le_sup_of_le_left (le_iSup_of_le x le_rfl))
  · rcases P.exists_place_or_inner i a with ⟨x, rfl⟩ | ⟨a', b', hab', rfl⟩
    · obtain ⟨y, hy, rfl⟩ := P.exists_glue hab.1
      exact le_sup_of_le_left (le_sup_of_le_right
        (le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le ⟨hy, hab.2⟩ le_rfl))))
    · obtain rfl : b = (P.inner i b'.1, b'.2) :=
        Option.some.inj (hab.1.symm.trans (P.mate_inner i a' b' hab'))
      exact le_sup_of_le_right (le_sup_of_le_right (le_iSup_of_le a' (le_iSup_of_le b'
        (le_iSup_of_le ⟨hab', (hout a').symm.trans hab.2⟩ (e₂ a' b' hab').ge))))
  · exact le_sup_of_le_left (le_iSup_of_le (P.outside i x) le_rfl)
  · refine le_sup_of_le_right (le_iSup_of_le (P.place i x) (le_iSup_of_le (P.place i y)
      (le_iSup_of_le ⟨?_, hxy.2⟩ le_rfl)))
    show (P.system i).mate _ = _
    rw [P.mate_place, hxy.1]
    rfl
  · exact le_sup_of_le_left (le_iSup_of_le (P.inner i s) (e₁ s).le)
  · refine le_sup_of_le_right (le_iSup_of_le (P.inner i a.1, a.2)
      (le_iSup_of_le (P.inner i b.1, b.2)
        (le_iSup_of_le ⟨P.mate_inner i a b hab.1, ?_⟩ (e₂ a b hab.1).le)))
    exact (hout a).trans hab.2

/-- The outer part misses the copy of the interior. -/
theorem outerFigure_ne_carry (i : ι) {p : ℝ × ℝ × ℝ} (hp : p ∈ interior M.space) :
    (∀ z ∈ (P.outerFigure h hB i).1, z.1 ≠ h (P.carry p)) ∧
      ∀ w ∈ (P.outerFigure h hB i).2, ∀ q, w.1 q ≠ h (P.carry p) := by
  have hout : ∀ x q, q ∈ DualModel.openTetrahedron →
      ((P.system i).map h hB).chart (P.outside i x) q ≠ h (P.carry p) := fun x q hq e => by
    rw [chart_map] at e
    obtain ⟨s, hs, -⟩ := P.exists_inner_of_chart_eq_carry hp
      (DualModel.openTetrahedron_subset_openStar hq) (h.injective e)
    exact P.inner_ne_outside i s x hs.symm
  simp only [outerFigure, Prod.fst_sup, Prod.snd_sup, Prod.fst_iSup, Prod.snd_iSup,
    sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro z (⟨x, _, ⟨j, s, hs, _, _, _, _, _, rfl⟩, rfl⟩ | ⟨x, y, _, _, ⟨_, _, _, _, _, rfl⟩, rfl⟩)
    · exact hout x _ (DualModel.leg_mem_openTetrahedron j hs)
    · intro e
      have e' := h.injective (((P.system i).sew_map h hB _ _ _).symm.trans e)
      rw [sew_of_le _ _ _ le_rfl] at e'
      refine P.faceMap_place_ne_carry (i := i) x ?_ ?_ hp e' <;> simp
  · rintro w (⟨x, _, hw, -, hs⟩ | ⟨x, y, _, _, hw, -⟩) q
    · simp only [DualModel.pieceFigure, mem_singleton_iff] at hw
      subst hw
      obtain ⟨ρ, hρ, -⟩ := hs
      rw [hρ q]
      refine hout x _ (DualModel.square_mem_openTetrahedron ?_)
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (ρ q).2
      refine ⟨⟨h₁, h₂⟩, ?_⟩
      split <;> constructor <;> simp only <;> linarith
    · exact absurd hw (notMem_empty _)

/-- **Copies of a model ball as drawings in one column.** -/
theorem exists_column [Finite ι] (hor : ∀ i, (P.system i).IsOriented V.orientation) (i₀ : ι)
    (hfree : ∀ a, (P.system i₀).mate a = none →
      (∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, (P.system i₀).chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, (P.system i₀).chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z)) :
    ∃ (h : V.carrier ≃ₜ V.carrier)
      (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) h ∧
      ∃ (hr : ∀ i, ((P.system i).map h hB).IsRegular) (χ : ℝ × ℝ × ℝ → V.carrier)
        (U : Set (ℝ × ℝ × ℝ)) (rest : BordismFigure C V.carrier),
        IsSpaceChart V.orientation χ U ∧ column ⊆ U ∧
        (∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) ∧
        ∀ i (hd : (P.mapData h hB i).MarksMatch),
          ((P.mapData h hB i).ribbons (hr i) hd).figure =
            rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ
              (RT.drawingColumn M.bottom M.top (M.drawing i).figure) := by
  obtain ⟨h, hB, hh, hr, hcol⟩ := P.exists_regular hor i₀ hfree
  set φ := h ∘ P.carry with hφ
  set χ := φ ∘ M.chart with hχ
  have hM : ∀ p ∈ M.domain,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ M.chart p := fun p hp => by
    refine Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint (M.isSpaceChart.isOpen.mem_nhds hp)
      M.isSpaceChart.contMDiffOn ?_
    obtain ⟨A, hA, -⟩ := M.isSpaceChart.preservesAt p hp
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) M.chart p) = ⇑A from
      funext fun v => (hA v).symm]
    exact A.bijective
  set G := {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ p ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt V.orientation χ p}
  have hG : column ⊆ interior G := fun p hp => by
    obtain ⟨hd, ho⟩ := hcol _ (mem_image_of_mem _ hp)
    have hdp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ p :=
      IsLocalDiffeomorphAt.comp _ _ (hM p (M.column_subset hp)) hd
    have hop := ho.comp (M.isSpaceChart.preservesAt p (M.column_subset hp))
      (hd.mdifferentiableAt (by simp))
      (M.isSpaceChart.mdifferentiableAt (M.column_subset hp))
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(isOpen_setOf_isLocalDiffeomorphAt χ).mem_nhds hdp,
      hop.eventually (hdp.contMDiffAt.of_le (by simp))] with q h₁ h₂ using ⟨h₁, h₂⟩
  set rest : BordismFigure C V.carrier := P.outerFigure h hB i₀ ⊔ pushFigure φ M.rest with hrest
  have hint : (∀ z ∈ M.rest.1, z.1 ∈ interior M.space) ∧
      ∀ w ∈ M.rest.2, ∀ q, w.1 q ∈ interior M.space := by
    constructor
    · intro z hz
      have := (M.figure_eq i₀).ge.1 (Or.inl hz)
      obtain ⟨z₀, hz₀, rfl⟩ := this
      exact (spaceFigure_mem_interior M i₀).1 z₀ hz₀
    · intro w hw q
      obtain ⟨w₀, hw₀, -, ρ, hρ, -⟩ := (M.figure_eq i₀).ge.2 (Or.inl hw)
      rw [hρ q]
      exact (spaceFigure_mem_interior M i₀).2 w₀ hw₀ (ρ q)
  have hinj : InjOn φ (interior M.space) := h.injective.comp_injOn P.injOn_carry
  refine ⟨h, hB, hh, hr, χ, M.domain ∩ interior G, rest,
    ⟨M.isSpaceChart.isOpen.inter isOpen_interior,
      fun p hp => (interior_subset hp.2).1.contMDiffAt.contMDiffWithinAt,
      ((hinj.comp M.isSpaceChart.injOn M.mapsTo_chart).mono inter_subset_left),
      fun p hp => (interior_subset hp.2).2⟩,
    subset_inter M.column_subset hG, ?_, ?_, fun i hd => ?_⟩
  · rintro z (hz | ⟨z₀, hz₀, rfl⟩) ⟨p, hp, e⟩
    · exact (P.outerFigure_ne_carry i₀
        (M.mapsTo_chart (M.column_subset (columnSlab_subset_column hp)))).1 z hz e.symm
    · exact M.rest_strands z₀ hz₀ ⟨p, hp, (hinj (hint.1 z₀ hz₀)
        (M.mapsTo_chart (M.column_subset (columnSlab_subset_column hp))) e.symm).symm⟩
  · rintro w (hw | ⟨w₀, hw₀, -, ρ, hρ, -⟩) q ⟨p, hp, e⟩
    · exact (P.outerFigure_ne_carry i₀ (M.mapsTo_chart (M.column_subset hp))).2 w hw q e.symm
    · rw [hρ q] at e
      exact M.rest_coupons w₀ hw₀ (ρ q) ⟨p, hp, (hinj (hint.2 w₀ hw₀ (ρ q))
        (M.mapsTo_chart (M.column_subset hp)) e.symm).symm⟩
  · rw [DualData.figure_ribbons, P.innerFigure_map_eq hr i, P.outerFigure_eq h hB i i₀, hrest,
      sup_assoc]
    refine congrArg (P.outerFigure h hB i₀ ⊔ ·) ?_
    show Figure.image (𝓡∂ (2 + 1)) φ (M.data i).spaceFigure = _
    conv_lhs => rw [← comp_id φ]
    rw [← pushFigure_image φ id (M.data i).spaceFigure fun z hz => ⟨?_, differentiableAt_id⟩,
      M.figure_eq, pushFigure_sup, pushFigure_image φ M.chart _ fun z hz => ?_]
    · have hp := columnSlab_subset_column (RT.drawingColumn_mem_columnSlab hz)
      exact ⟨(hcol _ (mem_image_of_mem _ hp)).1.mdifferentiableAt (by simp),
        (M.isSpaceChart.mdifferentiableAt (M.column_subset hp)).differentiableAt⟩
    · simp only [DualData.spaceFigure, Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion,
        mem_union, mem_iUnion] at hz
      rcases hz with ⟨t, _, ⟨j, s, hs, _, _, _, _, _, rfl⟩, rfl⟩ |
        ⟨a, b, hab, _, ⟨_, _, _, _, _, rfl⟩, rfl⟩
      · exact P.mdifferentiableAt_carry_piece (hr i) t (leg_mem_regularSet j hs)
      · exact P.mdifferentiableAt_carry_cross (hr i) hab.1

end ModelBall.Placement

end DefectTQFT

end
