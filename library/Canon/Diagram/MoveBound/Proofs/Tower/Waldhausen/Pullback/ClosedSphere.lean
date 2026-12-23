/-
A class of glued points gives a sphere that bounds a ball.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.PatternSurface
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceGroup
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitMap
import Canon.Lemmas.LowDimensionalTopology.Tower.StillFaces
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.ClosedComponents

/-!
# Closed classes bound balls

A step along the pattern is sent by a split map to slides along the surface of a cut of the target.
So a loop in the part at a class goes into the free group of those slides, faithfully when the map
is null on null walks alone and discs retreat into the surface.  A part without boundary is then a
sphere, and it bounds a ball in an irreducible space.

## Main results

* `LowDimensionalTopology.Tower.placeMap_mem_faceSet`: placed points lie in the face of their member.
* `LowDimensionalTopology.Tower.weight_surfaceStep_mem`: the weight of a step along the surface.
* `LowDimensionalTopology.Tower.boundsBall_classPart`: the ball.
-/

open Set Function Relation Topology unitInterval NormalSurface NormalSurfaces
open NormalSurfaces.Retriangulate Manifold3 NormalSurfaces.Haken.Hierarchy
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open Canon.Chartwise LowDimensionalTopology.ListedGroup StateCircles
open NormalSurfaces.Knottedness.Simplicial (far)
open NormalSurfaces.Conjugacy (walkVal labelPoint labelPoint_mem faceSet mem_faceSet faceSet_subset
  convex_faceSet wordGroup mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A placed point lies in the face of a member at its labels. -/
theorem placeMap_mem_faceSet {τ : Type} {N : ℕ} {v : τ → Fin 4 → Fin (N + 1)} {t : τ}
    (hv : ∀ t, Injective (v t)) {m : List ℕ} (hm : ∀ b, (v t b : ℕ) ∈ m) {y : Fin 4 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 4)) : placeMap v t y ∈ faceSet N m := by
  refine mem_faceSet.2 ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · by_cases h : ∃ b, v t b = i
    · obtain ⟨b, rfl⟩ := h
      exact (placeMap_apply_label hv t y b).symm ▸ hy.1 b
    · exact (placeMap_apply_of_notMem t y (not_exists.1 h)).symm.le
  · rw [← hy.2]
    simp [placeMap, Finset.sum_apply, Pi.single_apply, Finset.sum_comm]
  · exact placeMap_apply_of_notMem t y fun b e => hi (e ▸ hm b)

variable {d dY : ℕ × List (List ℕ)} {n : ℕ} {v : Fin n → Fin 4 → Fin (d.1 + 1)}
  {h : IsStageData v} {x : Fin n × Fin 10 → ℕ} {hx : IsLabelledNumbers v x}
  {V' : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ} {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
  {s₀ j B L A : ℕ} {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {s : Point (h.numbersPattern hx).count → Bool}
  {r : Point (h.numbersPattern hx).count → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
  {τ : Point (h.numbersPattern hx).count → List (Fin (dY.1 + 1))}

/-- **The weight of a step along the surface is that of closed slides.** -/
theorem weight_surfaceStep_mem (hdY : IsTetrahedronList dY) (hy : IsTargetCut s₀ j dY V' y)
    (hπ : IsWalkMap (listFace d) (listFace dY) L A f π)
    (hmap : (h.numbersPattern hx).IsSplitMap (stillFaces (listFace dY)) (IsCrossed V' y) pos
      (fun a => f (h.vertexLabel a)) (fun a b => π (h.vertexLabel a) (h.vertexLabel b)) B s r τ)
    (p₀ : Point (h.edgePoints x)) :
    ∃ c : Point (h.edgePoints x) → wordGroup (faceWords dY),
      ∀ p q, ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p →
        (h.numbersPattern hx).SurfaceStep p q →
        c p * walkVal (edgeVal dY) ((π (h.vertexLabel (Pattern.pointVertex p))
          (h.vertexLabel (Pattern.pointVertex q))).map Fin.val) * (c q)⁻¹ ∈
          Subgroup.closure {g : wordGroup (faceWords dY) |
            ∃ l : List (Fin (dY.1 + 1) × Fin (dY.1 + 1)),
              l.head? = some (r p₀) ∧ l.getLast? = some (r p₀) ∧
                l.IsChain (IsSlide (listFace dY) (IsCrossed V' y)) ∧
                walkVal (edgeVal dY) ((l.map Prod.fst).map Fin.val) = g} := by
  classical
  have hX := hy.isMarking hdY
  -- the value of slides one after the other
  have hjoin : ∀ {l l' : List (Fin (dY.1 + 1) × Fin (dY.1 + 1))} {a},
      l.getLast? = some a → l'.head? = some a →
      walkVal (edgeVal dY) (((l ++ l'.tail).map Prod.fst).map Fin.val) =
        walkVal (edgeVal dY) ((l.map Prod.fst).map Fin.val) *
          walkVal (edgeVal dY) ((l'.map Prod.fst).map Fin.val) := by
    intro l l' a hl hl'
    obtain ⟨l, rfl⟩ := exists_eq_concat hl
    obtain ⟨l', rfl⟩ := exists_eq_cons hl'
    simp only [List.map_append, List.map_cons, List.map_nil, List.tail_cons, List.append_assoc,
      List.singleton_append]
    exact walkVal_append _ _ _ _
  let Slides : Fin (dY.1 + 1) × Fin (dY.1 + 1) → Fin (dY.1 + 1) × Fin (dY.1 + 1) →
      wordGroup (faceWords dY) → Prop := fun a b g => ∃ l : List _, l.head? = some a ∧
    l.getLast? = some b ∧ l.IsChain (IsSlide (listFace dY) (IsCrossed V' y)) ∧
      walkVal (edgeVal dY) ((l.map Prod.fst).map Fin.val) = g
  have hcomp : ∀ {a b c g g'}, Slides a b g → Slides b c g' → Slides a c (g * g') := by
    rintro a b c _ _ ⟨l, h₀, h₁, hl, rfl⟩ ⟨l', h₀', h₁', hl', rfl⟩
    obtain ⟨l', rfl⟩ := exists_eq_cons h₀'
    refine ⟨l ++ l', by rw [List.head?_append, h₀]; rfl, ?_,
      hl.append (List.isChain_cons.1 hl').2 fun u hu w hw => ?_,
      hjoin (l' := b :: l') h₁ rfl⟩
    · rw [List.getLast?_append, h₁]
      rw [List.getLast?_cons] at h₁'
      cases hlast : l'.getLast? <;> simp [hlast] at h₁' ⊢ <;> exact h₁'
    · rw [h₁, Option.mem_def, Option.some.injEq] at hu
      exact hu ▸ (List.isChain_cons.1 hl').1 w hw
  have hone : ∀ a, Slides a a 1 := fun a => ⟨[a], rfl, rfl, List.isChain_singleton a, rfl⟩
  -- a step is a slide with the value of its track
  have hstep : ∀ {p q}, (h.numbersPattern hx).SurfaceStep p q → Slides (r p) (r q)
      (walkVal (edgeVal dY) ((τ p).map Fin.val) * walkVal (edgeVal dY) ((π (h.vertexLabel
        (Pattern.pointVertex p)) (h.vertexLabel (Pattern.pointVertex q))).map Fin.val) *
        (walkVal (edgeVal dY) ((τ q).map Fin.val))⁻¹) := by
    intro p q e
    obtain ⟨l, h₀, h₁, hl, -, hmove⟩ := hmap.surface p q e
    refine ⟨l, h₀, h₁, hl.imp fun _ _ => (isSlide_stillFaces_iff hX).1, ?_⟩
    rw [edgeWalkVal_eq_of_movesWithin (movesWithin_stillFaces_iff.1 hmove)]
    obtain ⟨u, hu⟩ := exists_eq_cons (hπ.ends (h.vertexLabel (Pattern.pointVertex p))
      (h.vertexLabel (Pattern.pointVertex q))).1
    have hlast : (π (h.vertexLabel (Pattern.pointVertex p))
        (h.vertexLabel (Pattern.pointVertex q)) ++ (τ q).reverse).head? =
        some (f (h.vertexLabel (Pattern.pointVertex p))) := by
      rw [hu]; rfl
    rw [walkVal_edgeVal_join (hmap.track p).last hlast, walkVal_edgeVal_join
      (hπ.ends _ _).2 (v := (τ q).reverse) (by rw [List.head?_reverse]; exact (hmap.track q).last),
      walkVal_edgeVal_reverse, mul_assoc]
  have hchain : ∀ {p q}, ReflTransGen (h.numbersPattern hx).SurfaceStep p q →
      ∃ g, Slides (r p) (r q) g := by
    intro p q e
    induction e with
    | refl => exact ⟨1, hone _⟩
    | tail _ e ih => exact ⟨_, hcomp ih.choose_spec (hstep e)⟩
  -- the value up to a point, with its track
  refine ⟨fun p => if e : ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p then
    (hchain e).choose * walkVal (edgeVal dY) ((τ p).map Fin.val) else 1, fun p q hp hpq => ?_⟩
  have hq := hp.tail hpq
  dsimp only
  rw [dif_pos hp, dif_pos hq]
  obtain ⟨gb, hb⟩ := hchain (h.reflTransGen_surfaceStep_symm hx hq)
  have h₁ := hcomp (hcomp (hchain hp).choose_spec (hstep hpq)) hb
  have h₂ := hcomp (hchain hq).choose_spec hb
  refine (show _ * (_ : wordGroup (faceWords dY))⁻¹ = _ from ?_) ▸
    Subgroup.mul_mem _ (Subgroup.subset_closure h₁)
      (Subgroup.inv_mem _ (Subgroup.subset_closure h₂))
  group

/-- **A class of glued points bounds a ball.** -/
theorem boundsBall_classPart (hd : IsTetrahedronList dY)
    (hmanY : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hy : IsTargetCut s₀ j dY V' y) (hπ : IsWalkMap (listFace d) (listFace dY) L A f π)
    (hnull : ∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
      (a :: w).IsChain (fun x y => listFace d x x y) → (a :: w).getLast? = some a →
      IsNullPath dY (walkImage f π (a :: w)) → IsNullPath d (a :: w))
    (hspace : tetrahedraSpace d = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap v t z) '' univ)
    (hmember : ∀ t, ∃ m ∈ d.2, ∀ b, (v t b : ℕ) ∈ m)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace d))
    (hret : DiscsRetreat (tetrahedraSpace d) (placedBand v x {0}))
    (hT : h.simplicialComplex.IsTriangular) (hinj : Injective h.vertexLabel)
    {ν : Fin n × Fin 7 × ℕ → Bool} (hν : IsEdgeSideChoice v x ν)
    (hlone : ∀ z ∈ edgeSet (tetrahedraSpace d), ∃ (u : Fin n) (w : stdSimplex ℝ (Fin 4))
      (e : Fin 4), placeMap v u w = z ∧ (w : Fin 4 → ℝ) e = 0 ∧
        ∀ q, ¬ Stage.Matched v (u, e) q)
    (hs : (h.numbersPattern hx).IsCoorientation s)
    (hmap : (h.numbersPattern hx).IsSplitMap (stillFaces (listFace dY)) (IsCrossed V' y) pos
      (fun a => f (h.vertexLabel a)) (fun a b => π (h.vertexLabel a) (h.vertexLabel b)) B s r τ)
    {p₀ : Point (h.edgePoints x)}
    (hcl : ∀ q, ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ q →
      h.simplicialComplex.kind q.1 = .glued) :
    BoundsBall (Subtype.val ⁻¹' h.classPart hx p₀ : Set (tetrahedraSpace d)) := by
  classical
  obtain ⟨Θ, hΘ₁, hΘ⟩ := exists_walkHom hπ
  obtain ⟨c, hc⟩ := weight_surfaceStep_mem hd hy hπ hmap p₀
  set H : Subgroup (wordGroup (faceWords dY)) := Subgroup.closure _
  have : IsFreeGroup H := hy.isFreeGroup_closure_slideValues hd hmanY (hmap.cross p₀).1
  set X := tetrahedraSpace d
  set T := labelTransport d
  let T' : PathTransport X (wordGroup (faceWords dY)) :=
    { toFun := fun γ => Θ (T.toFun γ)
      map_trans := fun γ γ' => by rw [T.map_trans, map_mul]
      map_homotopic := fun e => by rw [T.map_homotopic e] }
  choose m hm hvm using hmember
  have hface : ∀ t {w : Fin 4 → ℝ}, w ∈ stdSimplex ℝ (Fin 4) →
      placeMap v t w ∈ faceSet d.1 (m t) :=
    fun t _ hw => placeMap_mem_faceSet hx.label_injective (hvm t) hw
  have hsub : ∀ t, faceSet d.1 (m t) ⊆ X := fun t => faceSet_subset (hm t) (List.Subset.refl _)
  let tp : Point (h.edgePoints x) → Fin n := fun p => (h.dartCoord p.1).1
  let lab : Point (h.edgePoints x) → Fin (d.1 + 1) := fun p => v (tp p) (h.dartCoord p.1).2.1
  have hzm : ∀ p, h.pointPlace p ∈ faceSet d.1 (m (tp p)) := fun p =>
    hface _ (h.pointSpot_mem p).1
  have hlm : ∀ p, labelPoint d.1 (lab p) ∈ faceSet d.1 (m (tp p)) := fun p =>
    labelPoint_mem (Nat.lt_succ_iff.1 (lab p).isLt) (hvm _ _)
  let zX : Point (h.edgePoints x) → X := fun p => ⟨h.pointPlace p, hsub _ (hzm p)⟩
  have hlS : ∀ p, SameMember d (lab p) (lab p) := fun p =>
    ⟨Nat.lt_succ_iff.1 (lab p).isLt, Nat.lt_succ_iff.1 (lab p).isLt, _, hm (tp p), hvm _ _,
      hvm _ _⟩
  -- the straight path from the label of the tail
  let e : ∀ p, Path (labelVertex (hlS p)) (zX p) := fun p =>
    { toFun := fun q => ⟨(1 - (q : ℝ)) • labelPoint d.1 (lab p) + (q : ℝ) • h.pointPlace p,
        hsub _ (convex_faceSet _ _ (hlm p) (hzm p) (sub_nonneg.2 q.2.2) q.2.1
          (sub_add_cancel _ _))⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [labelVertex])
      target' := Subtype.ext (by simp [zX]) }
  let g : Point (h.edgePoints x) → wordGroup (faceWords dY) := fun p => c p * Θ (T.toFun (e p))
  -- one step
  have hstep : ∀ p q, ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p →
      (h.numbersPattern hx).SurfaceStep p q → ∀ δ : Path (zX p) (zX q),
      (∀ u, (δ u : Fin (d.1 + 1) → ℝ) ∈ faceSet d.1 (m (tp p))) →
        g p * T'.toFun δ * (g q)⁻¹ ∈ H := by
    intro p q hp hpq δ hδ
    obtain ⟨hq₁, hq₂⟩ : (lab q : ℕ) ∈ m (tp p) ∧ h.pointPlace q ∈ faceSet d.1 (m (tp p)) := by
      rcases hpq with rfl | rfl | rfl
      · have ht : tp ((h.numbersPattern hx).arc p) = tp p := (h.pointDisc_arc hx p).1
        exact ⟨ht ▸ hvm _ _, ht ▸ hzm _⟩
      · have ht : tp ((h.numbersPattern hx).flipPoint p) = tp p := (h.pointDisc_flipPoint hx p).1
        exact ⟨ht ▸ hvm _ _, ht ▸ hzm _⟩
      · by_cases hk : h.simplicialComplex.kind p.1 = .glued
        · refine ⟨?_, ?_⟩
          · have hlab := congrArg h.vertexLabel (vertexOf_glue (C := h.simplicialComplex) hk)
            rw [IsStageData.vertexLabel_vertexOf, IsStageData.vertexLabel_vertexOf_flip] at hlab
            simp only [lab, tp]
            rw [Pattern.fst_gluePoint]
            exact hlab ▸ hvm _ _
          · rw [(h.sidePlace_gluePoint hx hs hk true).2]
            exact hzm p
        · rw [(h.numbersPattern hx).gluePoint_eq_self hk]
          exact ⟨hvm _ _, hzm p⟩
    have hpq' : SameMember d (lab p) (lab q) :=
      ⟨Nat.lt_succ_iff.1 (lab p).isLt, Nat.lt_succ_iff.1 (lab q).isLt, _, hm (tp p), hvm _ _, hq₁⟩
    have hseg : T.toFun (e p) * T.toFun δ = stepVal d (lab p) (lab q) * T.toFun (e q) := by
      rw [← labelTransport_stepPath hpq', ← T.map_trans, ← T.map_trans]
      refine T.map_homotopic
          (homotopic_of_mem_faceSet (hm (tp p)) _ _ (fun u => ?_) fun u => ?_) <;>
        rw [Path.trans_apply] <;> split_ifs
      · exact convex_faceSet _ _ (hlm p) (hzm p) (sub_nonneg.2 (le_one _)) (nonneg _)
          (sub_add_cancel _ _)
      · exact hδ _
      · rw [coe_stepPath]
        exact convex_faceSet _ _ (hlm p) (labelPoint_mem (Nat.lt_succ_iff.1 (lab q).isLt) hq₁)
          (sub_nonneg.2 (le_one _)) (nonneg _) (sub_add_cancel _ _)
      · exact convex_faceSet _ _ (labelPoint_mem (Nat.lt_succ_iff.1 (lab q).isLt) hq₁) hq₂
          (sub_nonneg.2 (le_one _)) (nonneg _) (sub_add_cancel _ _)
    have hπv : Θ (stepVal d (lab p) (lab q)) = walkVal (edgeVal dY) ((π (h.vertexLabel
        (Pattern.pointVertex p)) (h.vertexLabel (Pattern.pointVertex q))).map Fin.val) :=
      hΘ₁ (lab p) (lab q) ⟨_, hm (tp p), hvm _ _, hvm _ _, hq₁⟩
    convert hc p q hp hpq using 1
    simp only [g, T', mul_assoc]
    rw [← mul_assoc (Θ (T.toFun (e p))), ← map_mul, hseg, map_mul, hπv]
    group
  have hrefl : ∀ p, Path (zX p) (zX p) := fun p => Path.refl _
  -- along a curve
  have hcurve : ∀ p q, (h.numbersPattern hx).SameCurve p q →
      ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p → ∀ δ : Path (zX p) (zX q),
      (∀ u, (δ u : Fin (d.1 + 1) → ℝ) ∈ faceSet d.1 (m (tp p))) →
        g p * T'.toFun δ * (g q)⁻¹ ∈ H := by
    intro p q hpq
    have htp : ∀ {a b}, (h.numbersPattern hx).SameCurve a b → tp a = tp b := fun e =>
      ((h.sameCurve_numbersPattern_iff hx _ _).1 e).1
    induction hpq with
    | rel a b e => exact fun ha => hstep a b ha (e.elim Or.inl fun e => Or.inr (Or.inl e))
    | refl a =>
      intro _ δ hδ
      rw [T'.map_homotopic (γ' := Path.refl (zX a))
        (homotopic_of_mem_faceSet (hm (tp a)) _ _ hδ fun _ => hzm a), T'.map_refl]
      simp
    | symm a b e ih =>
      intro hb δ hδ
      have := H.inv_mem (ih (hb.trans (h.reflTransGen_surfaceStep_symm hx
        (h.reflTransGen_of_sameCurve hx e))) δ.symm
        fun u => by rw [htp e]; exact hδ _)
      convert this using 1
      rw [T'.toFun_symm]
      group
    | trans a b c e₁ e₂ ih₁ ih₂ =>
      intro ha δ hδ
      obtain ⟨δ₁, hδ₁⟩ := PathTransport.exists_path_mem (a := zX a) (b := zX b)
        (convex_faceSet d.1 (m (tp a))) (hsub _) (hzm a) (htp e₁ ▸ hzm b)
      obtain ⟨δ₂, hδ₂⟩ := PathTransport.exists_path_mem (a := zX b) (b := zX c)
        (convex_faceSet d.1 (m (tp b))) (hsub _) (hzm b) (htp e₂ ▸ hzm c)
      rw [T'.map_homotopic (γ' := δ₁.trans δ₂) (homotopic_of_mem_faceSet (hm (tp a)) _ _ hδ
        fun u => by
          rw [Path.trans_apply]
          split_ifs
          exacts [hδ₁ _, htp e₁ ▸ hδ₂ _]), T'.map_trans]
      convert H.mul_mem (ih₁ ha δ₁ hδ₁)
        (ih₂ (ha.trans (h.reflTransGen_of_sameCurve hx e₁)) δ₂ hδ₂) using 1
      group
  -- round an edge
  have hlinked : ∀ p q, h.Linked hx p q → ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p →
      g p * (g q)⁻¹ ∈ H := by
    intro p q hpq
    induction hpq with
    | rel a b e =>
      intro ha
      obtain ⟨hk, rfl⟩ := e
      set w := (h.numbersPattern hx).gluePoint a
      have hz₁ : zX w = zX a := Subtype.ext (h.sidePlace_gluePoint hx hs hk true).2
      have hz₂ : zX ((h.numbersPattern hx).flipPoint w) = zX w :=
        Subtype.ext (h.sidePlace_flipPoint hx hs w true).2
      have s₁ := hstep a w ha (Or.inr (Or.inr rfl)) ((Path.refl (zX a)).cast rfl hz₁)
        fun _ => hzm a
      have s₂ := hstep w _ (ha.tail (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))
        ((Path.refl (zX w)).cast rfl hz₂) fun _ => hzm w
      rw [T'.map_cast, T'.map_refl] at s₁ s₂
      convert H.mul_mem s₁ s₂ using 1
      group
    | refl => intro _; simp
    | symm a b e ih =>
      intro hb
      convert H.inv_mem (ih (hb.trans (h.reflTransGen_surfaceStep_symm hx
        (IsStageData.Linked.spec h hx hs e).1))) using 1
      group
    | trans a b c e₁ e₂ ih₁ ih₂ =>
      intro ha
      convert H.mul_mem (ih₁ ha) (ih₂ (ha.trans (IsStageData.Linked.spec h hx hs e₁).1)) using 1
      group
  -- loops in the part
  let ι := {p // ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p}
  have hpiece : ∀ p, h.pointPiece hx p ⊆ faceSet d.1 (m (tp p)) := fun p z hz => by
    obtain ⟨w, -, rfl⟩ := hz
    exact hface _ w.2
  have hloop : ∀ γ : Path (zX p₀) (zX p₀), (∀ u, (γ u : Fin (d.1 + 1) → ℝ) ∈ h.classPart hx p₀) →
      g p₀ * T'.toFun γ * (g p₀)⁻¹ ∈ H :=
    PathTransport.mem_of_cells T' (ι := ι) (C := fun i => h.pointPiece hx i.1)
      (fun i => h.convex_pointPiece hx i.1) (fun i => h.isClosed_pointPiece hx i.1)
      (fun i => (hpiece i.1).trans (hsub _)) (b := fun i => zX i.1)
      (fun i => h.pointPlace_mem_pointPiece hx i.1) (fun i => g i.1) (fun i k z α β hα hβ => by
        have hzi : (z : Fin (d.1 + 1) → ℝ) ∈ h.pointPiece hx i.1 := by simpa using hα 1
        have hzk : (z : Fin (d.1 + 1) → ℝ) ∈ h.pointPiece hx k.1 := by simpa using hβ 1
        obtain ⟨y', hy', hyz⟩ := id hzk
        obtain ⟨w, w', e₁, e₂, e₃, e₄⟩ := h.exists_linked_of_mem hx hT hinj hs
          (h.discLevel_pointDisc hx k.1).1 hy' (hyz.symm ▸ hzi)
        have htw : tp w = tp i.1 := ((h.sameCurve_numbersPattern_iff hx _ _).1 e₁).1.symm
        have hww : zX w' = zX w := Subtype.ext (IsStageData.Linked.spec h hx hs e₂).2.2.2.1
        obtain ⟨δ₁, hδ₁⟩ := PathTransport.exists_path_mem (a := zX i.1) (b := zX w)
          (convex_faceSet d.1 (m (tp i.1))) (hsub _) (hzm _) (htw ▸ hzm w)
        obtain ⟨δ₂, hδ₂⟩ := PathTransport.exists_path_mem (a := zX k.1) (b := zX w')
          (convex_faceSet d.1 (m (tp k.1))) (hsub _) (hzm _)
          ((show tp w' = tp k.1 from e₃) ▸ hzm w')
        obtain ⟨δ₃, hδ₃⟩ := PathTransport.exists_path_mem (a := zX w) (b := z)
          ((convex_faceSet d.1 (m (tp i.1))).inter (convex_faceSet d.1 (m (tp k.1))))
          (inter_subset_left.trans (hsub _))
          ⟨htw ▸ hzm w, by rw [← hww]; exact (show tp w' = tp k.1 from e₃) ▸ hzm w'⟩
          ⟨hpiece _ hzi, hpiece _ hzk⟩
        rw [T'.map_homotopic (γ := α) (γ' := δ₁.trans δ₃) (homotopic_of_mem_faceSet (hm (tp i.1))
            _ _ (fun u => hpiece _ (hα u)) fun u => by
              rw [Path.trans_apply]; split_ifs
              exacts [hδ₁ _, (hδ₃ _).1]),
          T'.map_homotopic (γ := β) (γ' := δ₂.trans (δ₃.cast hww rfl))
            (homotopic_of_mem_faceSet (hm (tp k.1)) _ _ (fun u => hpiece _ (hβ u)) fun u => by
              rw [Path.trans_apply]; split_ifs
              exacts [hδ₂ _, (hδ₃ _).2]), T'.map_trans, T'.map_trans, T'.map_cast]
        have hw := i.2.trans (h.reflTransGen_of_sameCurve hx e₁)
        convert H.mul_mem (H.mul_mem (hcurve _ _ e₁ i.2 δ₁ hδ₁) (hlinked _ _ e₂ hw))
          (H.inv_mem (hcurve k.1 w' ((h.sameCurve_numbersPattern_iff hx _ _).2
            ⟨e₃.symm, e₄.symm⟩) k.2 δ₂ hδ₂)) using 1
        group)
      ⟨p₀, .refl⟩
  -- the part as an open piece of the surface
  set S := flatSet v x
  obtain ⟨hman₂, hbd, col, hcol, hcol₀⟩ := exists_flatCollar hspace hman hx hν
  have hflat : S = Subtype.val ⁻¹' placedBand v x {0} := by ext u; simp [S, flatSet, placedBand]
  let toB : C(S, placedBand v x {0}) :=
    ⟨fun u => ⟨(u : X).1, by simpa [hflat] using u.2⟩, by fun_prop⟩
  let toS : C(placedBand v x {0}, S) := ⟨fun u => ⟨⟨u, by
    obtain ⟨t, w, -, he⟩ := mem_iUnion.1 u.2
    exact he ▸ hsub t (hface t w.2)⟩, by rw [hflat]; exact u.2⟩, by fun_prop⟩
  let K : Set S := toB ⁻¹' (Subtype.val ⁻¹' h.classPart hx p₀)
  have hK : IsClopen K := (h.isClopen_classPart hx hT hinj hs p₀).preimage toB.continuous
  let m₀ : S := toS ⟨h.pointPlace p₀,
    h.pointPiece_subset_placedBand hx p₀ (h.pointPlace_mem_pointPiece hx p₀)⟩
  have hm₀ : m₀ ∈ K :=
    h.pointPiece_subset_classPart hx .refl (h.pointPlace_mem_pointPiece hx p₀)
  have hK2 : TopManifold.IsTopologicalManifold 2 K := hman₂.of_isOpen hK.2
  have : CompactSpace X := compactSpace_tetrahedraSpace (d := d)
  have : CompactSpace S := isCompact_iff_compactSpace.1
    (hflat ▸ (isClosed_placedBand_zero x v).preimage continuous_subtype_val).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1.isCompact
  have hKimg : (fun u : S => (u : X).1) '' K = h.classPart hx p₀ := by
    refine subset_antisymm (image_subset_iff.2 fun u hu => hu) fun z hz => ?_
    exact ⟨toS ⟨z, h.classPart_subset_placedBand hx p₀ hz⟩, hz, rfl⟩
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 ⟨⟨m₀, hm₀⟩,
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.isPreconnected_image).1
      (show IsPreconnected ((fun u : S => (u : X).1) '' K) from
        hKimg ▸ h.isPreconnected_classPart hx hs p₀)⟩
  have hb : Canon.manifoldBoundary 2 K = ∅ := by
    rw [← hK2.boundary_eq_other]
    refine eq_empty_iff_forall_notMem.2 fun u hu => ?_
    rw [TopManifold.boundary_subtype_of_isOpen hK.2, mem_preimage] at hu
    exact h.notMem_edgeSet_of_glued hx hT hinj hs hlone hcl u.2 ⟨_, (hbd u.1).1 hu, rfl⟩
  let incl : C(K, X) := ⟨fun u => u.1.1, by fun_prop⟩
  obtain ⟨φ, hφ⟩ := T'.exists_loopHom incl ⟨m₀, hm₀⟩ (g p₀)
  have hrange : φ.range ≤ H := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
    refine (show _ = φ (Path.Homotopic.Quotient.mk γ) from ?_) ▸ H.inv_mem
      (hloop ((γ.map incl.continuous).cast rfl rfl) fun u => (γ u).2)
    rw [hφ]
    show (g p₀ * T'.toFun (γ.map incl.continuous) * (g p₀)⁻¹)⁻¹ = _
    group
  have hφinj : Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun a ha => ?_
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
    have h1 := (hφ γ).symm.trans ha
    rw [conj_eq_one_iff, inv_eq_one] at h1
    let γB : Path (toB m₀) (toB m₀) := (γ.map continuous_subtype_val).map toB.continuous
    obtain ⟨F⟩ := homotopic_refl_of_discsRetreat hret ⟨fun u => (toS u : X), by fun_prop⟩
      (fun _ => rfl) γB (homotopic_refl_of_walkHom_eq_one hπ hnull hΘ _ (by
        exact (congrArg Θ (T.toFun_congr _ (γ.map incl.continuous) fun _ => rfl)).trans h1))
    have hF : ∀ q, toS (F q) ∈ K := fun q =>
      ((isPreconnected_range (toS.continuous.comp F.continuous)).subset_isClopen hK
        ⟨toS (F (0, 0)), ⟨(0, 0), rfl⟩, by
          rw [F.apply_zero]
          exact (γ 0).2⟩) ⟨q, rfl⟩
    refine Quotient.sound ⟨{
      toFun := fun q => ⟨toS (F q), hF q⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun q => Subtype.ext (Subtype.ext (Subtype.ext (by simp [toS, toB, γB])))
      map_one_left := fun q => Subtype.ext (Subtype.ext (Subtype.ext (by
        simp [toS, toB, γB, m₀])))
      prop' := fun u q hq => Subtype.ext (Subtype.ext (Subtype.ext (by
        simpa [toS, toB, γB] using congrArg Subtype.val (F.prop' u q hq)))) }⟩
  have : IsFreeGroup φ.range :=
    IsFreeGroup.ofMulEquiv (Subgroup.subgroupOfEquivOfLe hrange)
  have : IsFreeGroup (FundamentalGroup K ⟨m₀, hm₀⟩) :=
    IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hφinj).symm
  obtain ⟨sph⟩ := Canon.nonempty_homeomorph_sphere_of_isFreeGroup hK2.toOther hb ⟨m₀, hm₀⟩
  -- the sphere has a bicollar
  have hbc : IsOpenEmbedding
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => col ((sph.symm q.1).1, q.2)) :=
    hcol.comp ((hK.2.isOpenEmbedding_subtypeVal.comp sph.symm.isOpenEmbedding).prodMap
      IsOpenEmbedding.id)
  convert hirr _ hbc using 1
  ext z
  simp only [mem_preimage, hcol₀, mem_range]
  refine ⟨fun hz => ⟨sph ⟨toS ⟨z, h.classPart_subset_placedBand hx p₀ hz⟩, hz⟩, ?_⟩, ?_⟩
  · simp [toS]
  · rintro ⟨u, rfl⟩
    exact (sph.symm u).2

end LowDimensionalTopology.Tower
