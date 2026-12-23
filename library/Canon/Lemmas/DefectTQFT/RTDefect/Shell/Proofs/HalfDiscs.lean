/-
The 1-skeleta of a half-disc beside a line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripWord
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleAssembly

/-!
# 1-skeleta beside a line

Where a wall with the algebra `A` ends on a line with the module `M`, its 1-skeleton is a graph in a
half-disc: its strands meet in products and coproducts of `A`, and they end on the line in actions
and coactions.  All these graphs with the same ends have one value.

## Main definitions and results

* `DefectTQFT.RTDefect.IsTrivalent`: vertices with three strands.
* `DefectTQFT.RTDefect.IsHalfDiscSkeleton A M ℓ D`: the 1-skeleta of a half-disc beside a line.
* `DefectTQFT.RTDefect.IsHalfDiscSkeleton.presentedVal_eq`: they have one value.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C}

/-- Three strands meet at the coupon `c`: it is the product `m` or the coproduct `d`. -/
def IsTrivalent (D : Diagram X Y) (c : Fin D.graph.coupons) (m d : Arrow C) : Prop :=
  ((D.graph.legs c false).length = 2 ∧ (D.graph.legs c true).length = 1 ∧
      Arrow.mk (D.colouring.coupon c) = m) ∨
    (D.graph.legs c false).length = 1 ∧ (D.graph.legs c true).length = 2 ∧
      Arrow.mk (D.colouring.coupon c) = d

/-- A vertex of the 1-skeleton of a wall reads as pieces. -/
theorem IsTrivalent.readsAsPieces {A : C} [FrobeniusObj A] {D : Diagram X Y}
    {c : Fin D.graph.coupons} (h : IsTrivalent D c (.mk μ[A]) (.mk Δ[A])) :
    ReadsAsPieces A (D.graph.legs c false).length (D.graph.legs c true).length
      (Arrow.mk (D.colouring.coupon c)) := by
  obtain ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ := h
  · rw [h₁, h₂, h₃]
    exact readsAsPieces_mul A
  · rw [h₁, h₂, h₃]
    exact readsAsPieces_comul A

variable (A M : C) [FrobeniusObj A] [ModObj A M]

/-- The diagram `D` shows a **1-skeleton of a half-disc** in a wall with the algebra `A` that ends
on a line with the module `M`.  The half-disc is the part of the plane of the centres to the left of
the vertical at `ℓ`, and the line runs up on this vertical.  The skeleton is connected together with
the line, so that it divides the half-disc into discs and half-discs: strands of `A`, which are
framed by the normal of the wall, with products and coproducts of `A` at the points where three of
them meet, and with actions and coactions on `M` at their ends on the line. -/
structure IsHalfDiscSkeleton (ℓ : ℝ) (D : Diagram X Y) : Prop where
  /-- The skeleton and the line lie in the plane. -/
  isUpright : IsUprightDiagram D
  /-- Strands at a vertex are directed from its lower side to its upper side. -/
  dir : ∀ r e c top, (r, e) ∈ D.graph.legs c top → D.graph.dir r = true
  /-- The strands of `A` are to the left of the vertical, and the line runs up on it. -/
  ribbon : ∀ r, (D.colouring.ribbon r = A ∧ ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.1 < ℓ) ∨
    D.colouring.ribbon r = M ∧ D.graph.dir r = true ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.1 = ℓ ∧ 0 < (deriv (D.strand r) s).2.2
  /-- Three strands of `A` meet at a vertex, or one strand `a` of `A` ends or starts there on the
  line. -/
  coupon : ∀ c,
    (IsTrivalent D c (.mk μ[A]) (.mk Δ[A]) ∧
      ∀ r e top, (r, e) ∈ D.graph.legs c top → (D.strand r 0).2.1 < ℓ) ∨
    ∃ a r m, (D.strand a 0).2.1 < ℓ ∧ (D.strand r 0).2.1 = ℓ ∧ (D.strand m 0).2.1 = ℓ ∧
      (D.graph.legs c false = [(a, true), (r, true)] ∧ D.graph.legs c true = [(m, false)] ∧
          Arrow.mk (D.colouring.coupon c) = Arrow.mk γ[A, M] ∨
        D.graph.legs c false = [(r, true)] ∧ D.graph.legs c true = [(a, false), (m, false)] ∧
          Arrow.mk (D.colouring.coupon c) = Arrow.mk (coaction A M))
  /-- The line enters the half-disc at the bottom, where there is no end of the skeleton. -/
  bottom : X.colWord = [(M, true)] ∧ ∀ p ∈ X.pts, p.1.2 = ℓ
  /-- The line leaves the half-disc at the top. -/
  top : ∃ p ∈ Y.pts, p.1.2 = ℓ
  /-- The skeleton is connected together with the line. -/
  isPreconnected : _root_.IsPreconnected (planarTrace D)

/-- The morphism from `A` beside the row `u` to the row `τ` is the action on the line, which is all
of both rows. -/
inductive IsLineAct :
    ∀ u τ : List (C × Bool), (A ⊗ listObj signedObj u ⟶ listObj signedObj τ) → Prop
  | intro : IsLineAct [(M, true)] [(M, true)] (actBeside A M (𝟙_ C))

variable {A M}

omit [RightRigidCategory C] in
/-- Two actions one after the other are one action of the product. -/
theorem whiskerLeft_actBeside (U : C) : A ◁ actBeside A M U ≫ actBeside A M U =
    (α_ A A (M ⊗ U)).inv ≫ μ[A] ▷ (M ⊗ U) ≫ actBeside A M U := by
  have key (g : A ⊗ M ⟶ M) (h : A ◁ g ≫ g = (α_ A A M).inv ≫ μ[A] ▷ M ≫ g) :
      A ◁ ((α_ A M U).inv ≫ g ▷ U) ≫ (α_ A M U).inv ≫ g ▷ U =
        (α_ A A (M ⊗ U)).inv ≫ μ[A] ▷ (M ⊗ U) ≫ (α_ A M U).inv ≫ g ▷ U :=
    calc _ = 𝟙 _ ⊗≫ (A ◁ g ≫ g) ▷ U := by monoidal
      _ = _ := by rw [h]; monoidal
  exact key γ[A, M] (ModObj.mul_smul_self_flip M)

namespace IsLineAct

variable {u τ rest : List (C × Bool)}

/-- The unit acts trivially on the line. -/
theorem exists_unit (h : u = [(M, true)]) : ∃ φ : A ⊗ listObj signedObj u ⟶ listObj signedObj u,
    IsLineAct A M u u φ ∧ η[A] ▷ listObj signedObj u ≫ φ = (λ_ _).hom := by
  subst h
  refine ⟨_, .intro, ?_⟩
  have key (g : A ⊗ M ⟶ M) (h : η[A] ▷ M ≫ g = (λ_ M).hom) :
      η[A] ▷ (M ⊗ 𝟙_ C) ≫ (α_ A M (𝟙_ C)).inv ≫ g ▷ 𝟙_ C = (λ_ (M ⊗ 𝟙_ C)).hom :=
    calc _ = 𝟙 _ ⊗≫ (η[A] ▷ M ≫ g) ▷ 𝟙_ C := by monoidal
      _ = _ := by rw [h]; monoidal
  exact key γ[A, M] (ModObj.one_smul_self A M)

/-- The action on the line is determined. -/
theorem unique {φ φ' : A ⊗ listObj signedObj u ⟶ listObj signedObj τ} (h : IsLineAct A M u τ φ)
    (h' : IsLineAct A M u τ φ') : φ = φ' := by
  cases h
  cases h'
  rfl

/-- A strand that ends on the line multiplies into the action. -/
theorem comp_action {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj ((M, true) :: rest)}
    (h : IsLineAct A M u _ φ)
    (g : tensorList ([(A, true), (M, true)].map signedObj) ⟶
      tensorList ([(M, true)].map signedObj)) (hg : Arrow.mk g = Arrow.mk γ[A, M]) :
    A ◁ φ ≫ lineHom g rest = (α_ A A (listObj signedObj u)).inv ≫
      μ[A] ▷ listObj signedObj u ≫ φ := by
  cases h
  obtain rfl : g = γ[A, M] := (Arrow.mk_inj _ _).1 hg
  have e : lineHom (a := [(A, true), (M, true)]) (b := [(M, true)]) γ[A, M] [] =
      actBeside A M (𝟙_ C) := by
    show (A ◁ (M ◁ (λ_ (𝟙_ C)).inv ≫ (α_ M (𝟙_ C) (𝟙_ C)).inv) ≫
        (α_ A (M ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
      ((A ◁ (M ◁ 𝟙 (𝟙_ C) ≫ (ρ_ M).hom) ≫ 𝟙 _) ≫ γ[A, M] ≫ (ρ_ M).inv ≫ M ◁ 𝟙 (𝟙_ C)) ▷ 𝟙_ C ≫
        (α_ M (𝟙_ C) (𝟙_ C)).hom ≫ M ◁ (λ_ (𝟙_ C)).hom = (α_ A M (𝟙_ C)).inv ≫ γ[A, M] ▷ 𝟙_ C
    monoidal
  rw [e]
  exact whiskerLeft_actBeside (𝟙_ C)

/-- A strand that starts on the line slides along the action. -/
theorem comp_coaction {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj ((M, true) :: rest)}
    (h : IsLineAct A M u _ φ) :
    φ ≫ coaction A M ▷ listObj signedObj rest ≫ (α_ _ _ _).hom =
      Δ[A] ▷ listObj signedObj u ≫ (α_ A A (listObj signedObj u)).hom ≫ A ◁ φ := by
  cases h
  exact actBeside_comp_coaction A M (𝟙_ C)

end IsLineAct

namespace IsHalfDiscSkeleton

variable {ℓ : ℝ} {D D' : Diagram X Y}

/-- The left edge of a vertex with a strand of `A` is to the left of the line. -/
theorem plaque_lt (hD : IsHalfDiscSkeleton A M ℓ D) {c : Fin D.graph.coupons}
    {r : Fin D.graph.ribbons} {e top : Bool} (hr : (r, e) ∈ D.graph.legs c top)
    (h : (D.strand r 0).2.1 < ℓ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (D.plaque c (0, t)).2.1 < ℓ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have he : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hlt := ((hD.ribbon r).resolve_right fun h' => h.ne (h'.2.2 0 h0).1).2 _ he
  obtain ⟨x, hx, hp⟩ := exists_leg_point D hr
  obtain ⟨l, w, b, t', hlw, -, hq⟩ := hD.isUpright.upright c
  have htop : level top ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
  rw [hp, hq _ ⟨hx, htop⟩] at hlt
  rw [hq _ ⟨h0, ht⟩]
  have := mul_nonneg (sub_pos.2 hlw).le hx.1
  simp only [mul_zero, add_zero] at hlt ⊢
  linarith

/-- The line of the diagram. -/
theorem isLineSplit (hD : IsHalfDiscSkeleton A M ℓ D) :
    IsLineSplit A D (fun r => (D.strand r 0).2.1 = ℓ) (IsLineAct A M X.colWord) ℓ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hon {r} (hr : (D.strand r 0).2.1 = ℓ) :=
    (hD.ribbon r).resolve_left fun h => (h.2 0 h0).ne hr
  have hoff {r} (hr : (D.strand r 0).2.1 ≠ ℓ) :=
    (hD.ribbon r).resolve_right fun h => hr (h.2.2 0 h0).1
  have hstart {c r e top} (hr : (r, e) ∈ D.graph.legs c top) (h : (D.strand r 0).2.1 < ℓ) :
      StartsLeft D (fun r => (D.strand r 0).2.1 = ℓ) c := fun r' hr' s hs t ht _ =>
    (hD.plaque_lt hr h ht).trans_eq ((hon hr').2.2 s hs).1.symm
  refine ⟨⟨hD.isUpright, hD.dir, fun r hr => (hoff hr).1, fun r hr => ⟨(hon hr).2.1, fun s hs =>
    ((hon hr).2.2 s hs).2⟩, fun r r' hr hr' s hs s' hs' _ => ((hoff hr').2 s' hs').trans_eq
      ((hon hr).2.2 s hs).1.symm, fun c => ?_⟩, fun r hr s hs => ((hon hr).2.2 s hs).1.ge,
    fun r hr s hs => (hoff hr).2 s hs, fun c r e top hm hr t ht => ?_,
    fun c r _ hr s hs => ((hon hr).2.2 s hs).1⟩
  · obtain ⟨h, hno⟩ | ⟨a, r, m, ha, hr, hm, ⟨hb, ht, harr⟩ | ⟨hb, ht, harr⟩⟩ := hD.coupon c
    · exact Or.inl ⟨h.readsAsPieces, fun r e top hm => (hno r e top hm).ne⟩
    · refine Or.inr (Or.inr ⟨hstart (top := false) (e := true) (by simp [hb]) ha, a, r, m, hb, ht,
        ha.ne, hr, hm, fun rest g hg φ hφ => ?_⟩)
      suffices key : ∀ x y : C, x = M → y = M →
          ∀ g : tensorList ([(A, true), (x, true)].map signedObj) ⟶
            tensorList ([(y, true)].map signedObj),
          Arrow.mk g = Arrow.mk γ[A, M] → ∀ φ, IsLineAct A M X.colWord ((x, true) :: rest) φ →
            ∃ φ', IsLineAct A M X.colWord ((y, true) :: rest) φ' ∧
              A ◁ φ ≫ lineHom g rest = (α_ A A _).inv ≫ μ[A] ▷ _ ≫ φ' from
        key _ _ (hon hr).1 (hon hm).1 g (hg.trans harr) φ hφ
      rintro _ _ rfl rfl g hg φ hφ
      exact ⟨φ, hφ, hφ.comp_action g hg⟩
    · refine Or.inr (Or.inl ⟨hstart (top := true) (e := false) (by simp [ht]) ha, [r], [a], m,
        List.cons_ne_nil _ _, hb, ht, by simp [hr], by simp [ha.ne], hm,
        fun rest g hg _ φ hφ => ?_⟩)
      suffices key : ∀ x y : C, x = M → y = M →
          ∀ g : tensorList ([(x, true)].map signedObj) ⟶
            tensorList ((row A (List.replicate 1 true) ++ [(y, true)]).map signedObj),
          Arrow.mk g = Arrow.mk (coaction A M) →
          ∀ φ, IsLineAct A M X.colWord ([(x, true)] ++ rest) φ →
            ∃ φ', IsLineAct A M X.colWord ((y, true) :: rest) φ' ∧
              φ ≫ lineHom g rest ≫ (castIso signedObj (List.append_assoc _ _ _)).hom =
                spreadTail A ((y, true) :: rest) φ' 1 from
        key _ _ (hon hr).1 (hon hm).1 g (hg.trans harr) φ hφ
      rintro _ _ rfl rfl g hg φ hφ
      exact ⟨φ, hφ, FRS.comp_lineHom_boundaryFan A _ rest φ hφ.comp_coaction 1 g hg⟩
  · obtain ⟨-, hno⟩ | ⟨a, _, _, ha, -, -, ⟨hb, -⟩ | ⟨-, hb, -⟩⟩ := hD.coupon c
    · exact absurd hr (hno r e top hm).ne
    · exact hD.plaque_lt (top := false) (e := true) (by simp [hb]) ha ht
    · exact hD.plaque_lt (top := true) (e := false) (by simp [hb]) ha ht

/-- The ends on the line are those on the vertical, and the others are to the left of it. -/
theorem edgePoints_mem_iff (hD : IsHalfDiscSkeleton A M ℓ D) (top : Bool)
    (i : Fin (if top then Y else X).colWord.length) :
    (edgePoints (if top then Y else X) top i).1 ≤ ℓ ∧
      (edgePoints (if top then Y else X) top i ∈ tailTrace D (fun r => (D.strand r 0).2.1 = ℓ) ↔
        (edgePoints (if top then Y else X) top i).1 = ℓ) := by
  obtain ⟨b, -, hb⟩ := D.boundary_covered top
    ((if top then Y else X).pointList.get (i.cast (by rw [Boundary.colWord, List.length_map])))
    ((if top then Y else X).mem_pointList.1 (List.get_mem _ _))
  have he : edgePoints (if top then Y else X) top i = (D.strand b.1 (level b.2)).2 :=
    (congrArg Prod.snd hb).symm
  have hs : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [he, hD.isLineSplit.plane.mem_tailTrace_iff _ hs]
  rcases hD.ribbon b.1 with h | h
  · exact ⟨(h.2 _ hs).le, iff_of_false (h.2 0 h0).ne (h.2 _ hs).ne⟩
  · exact ⟨(h.2.2 _ hs).1.le, iff_of_true (h.2.2 0 h0).1 (h.2.2 _ hs).1⟩

/-- The line is the last end at the top. -/
theorem edgePoints_top_mem_iff (hD : IsHalfDiscSkeleton A M ℓ D) (hY : Y.IsCentred)
    (i : Fin Y.colWord.length) :
    edgePoints Y true i ∈ tailTrace D (fun r => (D.strand r 0).2.1 = ℓ) ↔
      i.1 + 1 = Y.colWord.length := by
  have hlen : Y.colWord.length = Y.pointList.length := by rw [Boundary.colWord, List.length_map]
  have hlt {i j : Fin Y.colWord.length} (h : i < j) :
      (edgePoints Y true i).1 < (edgePoints Y true j).1 :=
    List.pairwise_iff_getElem.1 hY.pairwise_pointList i j (hlen ▸ i.2) (hlen ▸ j.2) h
  have hle (i : Fin Y.colWord.length) : (edgePoints Y true i).1 ≤ ℓ :=
    (hD.edgePoints_mem_iff true i).1
  obtain ⟨p, hp, hpℓ⟩ := hD.top
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (Y.mem_pointList.2 hp)
  refine (hD.edgePoints_mem_iff true i).2.trans ⟨fun hi => by_contra fun hne => ?_, fun hi => ?_⟩
  · exact (hlt (i := i) (j := ⟨i.1 + 1, lt_of_le_of_ne i.2 hne⟩) i.1.lt_succ_self).not_ge
      ((hle _).trans_eq hi.symm)
  · rcases (show j ≤ i.1 by omega).eq_or_lt with rfl | h
    · exact hpℓ
    · exact absurd (hle i) (hpℓ.symm.trans_lt (hlt (i := ⟨j, hlen ▸ hj⟩) h)).not_ge

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **All 1-skeleta of a half-disc with the same ends have one value.** -/
theorem presentedVal_eq (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (hD : IsHalfDiscSkeleton A M ℓ D) (hD' : IsHalfDiscSkeleton A M ℓ D')
    (hX : X.IsCentred) (hY : Y.IsCentred) :
    D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY := by
  obtain ⟨φ, hφ, hunit⟩ := IsLineAct.exists_unit (A := A) hD.bottom.1
  obtain ⟨p, hp, -⟩ := hD.top
  have i₀ : Fin Y.colWord.length := ⟨0, by
    rw [Boundary.colWord, List.length_map]
    exact List.length_pos_of_mem (Y.mem_pointList.2 hp)⟩
  have hbot {E : Diagram X Y} (hE : IsHalfDiscSkeleton A M ℓ E) (i) :=
    (hE.edgePoints_mem_iff false i).2.2 (hE.bottom.2 _ (X.mem_pointList.1 (List.get_mem _ _)))
  have key {E : Diagram X Y} (hE : IsHalfDiscSkeleton A M ℓ E) {x} (hx : x ∈ planarTrace E) (i) :
      x ∈ connectedComponentIn (planarTrace E) (edgePoints Y true i) :=
    hE.isPreconnected.subset_connectedComponentIn (edgePoints_mem_planarTrace E true i) subset_rfl
      hx
  exact presentedVal_eq_of_same_linking_line hθ hs hμΔ (fun τ φ φ' => IsLineAct.unique) hφ hunit
    hD.isLineSplit hD'.isLineSplit hX hY (by rw [hD.bottom.1]; exact List.cons_ne_nil _ _)
    (hbot hD) (hbot hD') (hD.edgePoints_top_mem_iff hY) (hD'.edgePoints_top_mem_iff hY)
    (fun x hx => ⟨i₀, key hD hx i₀⟩) (fun x hx => ⟨i₀, key hD' hx i₀⟩) fun i j =>
      iff_of_true (key hD (edgePoints_mem_planarTrace D true j) i)
        (key hD' (edgePoints_mem_planarTrace D' true j) i)

end IsHalfDiscSkeleton

end DefectTQFT.RTDefect
