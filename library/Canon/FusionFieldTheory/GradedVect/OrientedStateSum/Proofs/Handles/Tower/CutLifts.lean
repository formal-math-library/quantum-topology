/-
The shifts by frames of normal vectors cut at the ends of a slab, and their parts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutShift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.OuterSquares

/-!
# Cut shifts by frames of normal vectors

A shift by frames of normal vectors is a retiming followed by the product of a level turned back
while its frames run.  Where the height varies along the slices at two values both edges have
refinements over four values, again a retiming and such a product, and on a part between two of
the four values these are the retiming and the product over that part.

## Main definitions

* `FusionFieldTheory.Handles.Tower.cutPart`: the part between two of four values.
* `FusionFieldTheory.Handles.Tower.cutFamily`, `FusionFieldTheory.Handles.Tower.outerFamily`:
  the intervals.
* `FusionFieldTheory.Handles.Tower.IsCutLift`: edges over four values whose long faces give a
  shift.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_cutLift`: **the cut edges of a shift.**
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {l : ℕ}

/-- The part of a surface over four values between two of them. -/
def cutPart (d : ⦋1⦌ ⟶ ⦋3⦌) : partObjIndex ⟶ loopIndex 1 cutSteps :=
  loopIndexMap 1 ((consFunctor 1).map ((d, 𝟙 (zeroIndex 1)) :
    ((⦋1⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋3⦌, zeroIndex 1)))

/-- The outer intervals in the first two directions and an interval of the last. -/
def outerFamily {r : ℝ} (hr : 0 < r) (L : IntSimplex 0 l) :
    ∀ i : Fin 3, IntSimplex (surfaceSteps i) l := fun i =>
  match i with
  | 0 => (levelIntervals outerValues monotone_outerValues hr).spatial fun _ => 0
  | 1 => (levelIntervals outerValues monotone_outerValues hr).spatial fun _ => 0
  | 2 => L

/-- The intervals of a surface over four values. -/
def cutFamily (xs : Fin 4 → ℝ) (hxs : Monotone xs) {r : ℝ} (hr : 0 < r) (L : IntSimplex 0 l) :
    ∀ i : Fin 3, IntSimplex (loopIndex 1 cutSteps i).len l := fun i =>
  match i with
  | 0 => (levelIntervals outerValues monotone_outerValues hr).spatial fun _ => 0
  | 1 => (levelIntervals xs hxs hr).spatial fun _ => 0
  | 2 => L

/-- The intervals of a part of a surface over four values are those of the part. -/
theorem reindex_cutFamily {xs : Fin 4 → ℝ} (hxs : Monotone xs) {r : ℝ} (hr : 0 < r)
    (L : IntSimplex 0 l) (d : ⦋1⦌ ⟶ ⦋3⦌) :
    (fun i => (cutFamily xs hxs hr L i).reindex (cutPart d i).toOrderHom) =
      partFamily (fun j => xs (d.toOrderHom j)) (monotone_partValues hxs d) hr L := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact IntSimplex.ext (funext fun j => congrArg L.a (Subsingleton.elim (α := Fin 1) _ j))
      (funext fun j => congrArg L.b (Subsingleton.elim (α := Fin 1) _ j))

/-- The outer intervals refined at two values are those over four values. -/
theorem cutIntervals_eq_cutFamily {r a b : ℝ} {hr : 0 < r} {hab : a ≤ b}
    {hxs : Monotone ![-4, a, b, 4]} {I : ∀ i, IntSimplex (loopIndex 2 (zeroIndex 1) i).len l}
    {L : IntSimplex 0 l} (hI : I = outerFamily hr L) {h₀ : ∀ s, (I 1).b 0 s ≤ a - r}
    {h₁ : ∀ s, b + r ≤ (I 1).a (Fin.last _) s} :
    cutIntervals I hr hab h₀ h₁ = cutFamily ![-4, a, b, 4] hxs hr L := by
  subst hI
  funext i
  fin_cases i
  · rfl
  · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    · change Fin 4 at j
      fin_cases j <;> rfl
  · rfl

/-- The two outer intervals lie off the windows of values between them. -/
theorem outerFamily_bounds {r a b : ℝ} (hr : 0 < r) (L : IntSimplex 0 l) (ha : -4 + r ≤ a - r)
    (hb : b + r ≤ 4 - r) (s : ExtSimplex l) :
    (outerFamily hr L 1).b 0 s ≤ a - r ∧ b + r ≤ (outerFamily hr L 1).a (Fin.last _) s :=
  ⟨ha, hb⟩

/-- A function varying along the slices takes every value on a vector with given first
coordinate. -/
theorem exists_sliceVector {f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : f (EuclideanSpace.single 1 1) ≠ 0 ∨ f (EuclideanSpace.single 2 1) ≠ 0) (v y : ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 3), f u = y ∧ u 0 = v := by
  obtain ⟨k, hk, hk0⟩ : ∃ k : Fin 3, f (EuclideanSpace.single k 1) ≠ 0 ∧ k ≠ 0 := by
    rcases h with h | h
    exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
  refine ⟨v • EuclideanSpace.single 0 1 + ((y - v * f (EuclideanSpace.single 0 1)) /
    f (EuclideanSpace.single k 1)) • EuclideanSpace.single k 1, ?_, by simp [hk0.symm]⟩
  simp [map_add, map_smul, div_mul_cancel₀ _ hk]

variable {X X₂ Q Q' : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [TopologicalSpace X₂] {E₂ : X₂ → Type}
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
  {φ : Q → OrthonormalFrameB 2 E₂} {φ' : Q' → OrthonormalFrameB 3 E}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
  {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E} {T : EuclideanSpace ℝ (Fin 3) → ℝ}
  {xs : Fin 4 → ℝ} {r : ℝ}

omit [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] in
/-- The part of the graph of a family of products in smaller boxes is the graph in these boxes. -/
theorem NormalFrames.liftGraph_inter (N : NormalFrames φ φ' Φ f) (i : Fin 2)
    (G : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ) (θ τ : ExtSimplex l → ℝ) {K K' : Fin 3 → ℕ}
    (I : ∀ j, IntSimplex (K j) l) (J : ∀ j, IntSimplex (K' j) l) (h : boxFamily J ⊆ boxFamily I) :
    N.liftGraph i G θ τ I ∩ {z | z.1.1.2 ∈ boxFamily J} = N.liftGraph i G θ τ J := by
  ext z
  constructor
  · rintro ⟨⟨s, q, a, t, d, hw, hG, -, ha, rfl⟩, hb⟩
    exact ⟨s, q, a, t, d, hw, hG, hb, ha, rfl⟩
  · rintro ⟨s, q, a, t, d, hw, hG, hb, ha, rfl⟩
    exact ⟨⟨s, q, a, t, d, hw, hG, h hb, ha, rfl⟩, hb⟩

/-- The part of a retiming over four values is the retiming over the part. -/
theorem cutPart_retimed {hxs : Monotone xs} {hr : 0 < r} {L : IntSimplex 0 l}
    {s : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋l⦌}
    {a c : ExtSimplex l → ℝ} (hI : s.1.1 = cutFamily xs hxs hr L)
    (hG : s.1.2 0 = retimedGraph T a c s.1.1 f) (d : ⦋1⦌ ⟶ ⦋3⦌) :
    let t := (((oriented E).obj (1 : ℕ)).map (cutPart d).op).app (op ⦋l⦌) s
    t.1.1 = partFamily (fun j => xs (d.toOrderHom j)) (monotone_partValues hxs d) hr L ∧
      t.1.2 0 = retimedGraph T a c t.1.1 f := by
  refine ⟨(congrArg (fun J => fun i => (J i).reindex (cutPart d i).toOrderHom) hI).trans
    (reindex_cutFamily hxs hr L d), ?_⟩
  show s.1.2 0 ∩ _ = _
  rw [hG]
  exact retimedGraph_inter a c _ _ f (boxFamily_reindex_subset s.1.1 _)

/-- The part of a product over four values is the product over the part. -/
theorem cutPart_lifted {N : NormalFrames φ φ' Φ f} {i : Fin 2} {hxs : Monotone xs} {hr : 0 < r}
    {L : IntSimplex 0 l} {s : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋l⦌}
    {G : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ} {θ τ : ExtSimplex l → ℝ}
    (hI : s.1.1 = cutFamily xs hxs hr L) (hG : s.1.2 0 = N.liftGraph i G θ τ s.1.1)
    (d : ⦋1⦌ ⟶ ⦋3⦌) :
    let t := (((oriented E).obj (1 : ℕ)).map (cutPart d).op).app (op ⦋l⦌) s
    t.1.1 = partFamily (fun j => xs (d.toOrderHom j)) (monotone_partValues hxs d) hr L ∧
      t.1.2 0 = N.liftGraph i G θ τ t.1.1 := by
  refine ⟨(congrArg (fun J => fun i => (J i).reindex (cutPart d i).toOrderHom) hI).trans
    (reindex_cutFamily hxs hr L d), ?_⟩
  show s.1.2 0 ∩ _ = _
  rw [hG]
  exact N.liftGraph_inter i G θ τ _ _ (boxFamily_reindex_subset s.1.1 _)

/-- The edges `s₁` and `s₂` over four values meet, avoid the intervals of the first direction, and
their long faces give the inverse of the isomorphism `s` as a composite of two paths of closed
cells. -/
def IsCutLift {q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {hq : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) q}
    {x : (closedCells 2 (n := 1) (oriented E)).Obj}
    (s : hoCat.mk (surfaceObj q hq) ≅ hoCat.mk x)
    (s₁ s₂ : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌) : Prop :=
  AvoidsIntervals (k := 1) (m := 2) s₁ ∧ AvoidsIntervals (k := 1) (m := 2) s₂ ∧
    StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) s₁ =
      StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) s₂ ∧
    ∃ (m : (closedCells 2 (n := 1) (oriented E)).Obj)
      (h₁ : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm
        ((((oriented E).obj (1 : ℕ)).map (longCutFace (zeroIndex 1)).op).app (op ⦋1⦌) s₁)))
      (h₂ : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm
        ((((oriented E).obj (1 : ℕ)).map (longCutFace (zeroIndex 1)).op).app (op ⦋1⦌) s₂)))
      (e₁₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ h₁ = SSet.const x)
      (e₁₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ h₁ = SSet.const m)
      (e₂₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ h₂ = SSet.const m)
      (e₂₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ h₂ =
        SSet.const (surfaceObj q hq)),
      s.inv = pathHom _ e₁₀ e₁₁ ≫ pathHom _ e₂₀ e₂₁

/-- **The cut edges of a shift.** A shift by frames of normal vectors from a surface in the outer
intervals to a level, cut at two values at which the height varies along the slices, is given by
a retiming and a product over four values with common middle end. -/
theorem exists_cutLift {N : NormalFrames φ φ' Φ f} {i : Fin 2}
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} {c c' : ℝ}
    {I : ∀ k : Fin 3, IntSimplex (surfaceSteps k) 0}
    {q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {hq : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) q}
    {x : (closedCells 2 (n := 1) (oriented E)).Obj}
    {s : hoCat.mk (surfaceObj q hq) ≅ hoCat.mk x} (hs : IsNormalShift N i T c' h c I s)
    (hT : ContDiff ℝ ∞ T) (hr : 0 < r) {a b : ℝ} (hab : a ≤ b)
    (ha : -4 + r ≤ a - r) (hb : b + r ≤ 4 - r) (hxs : Monotone ![-4, a, b, 4])
    (hI : I = outerFamily hr (levelIntervals (fun _ : Fin 1 => c') monotone_const hr))
    (hqI : q.1.1 = outerFamily hr (IntSimplex.unit _ 0))
    (hvary₁ : ∀ z, T z ∈ Icc (c' - r) (c' + r) → |z 0 - a| ≤ r ∨ |z 0 - b| ≤ r →
      fderiv ℝ T z (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T z (EuclideanSpace.single 2 1) ≠ 0)
    (hvary₂ : ∀ z, h z = c → |z 0 - a| ≤ r ∨ |z 0 - b| ≤ r →
      fderiv ℝ h z (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ h z (EuclideanSpace.single 2 1) ≠ 0) :
    ∃ s₁ s₂ : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌,
      s₁.1.1 = cutFamily ![-4, a, b, 4] hxs hr
        ((levelIntervals (fun _ : Fin 1 => c') monotone_const hr).spatial fun _ => 0) ∧
      s₁.1.2 0 = retimedGraph T (fun u => Real.smoothTransition (u.1 1)) (fun _ => c') s₁.1.1 f ∧
      s₂.1.1 = cutFamily ![-4, a, b, 4] hxs hr
        (mixIntervals (levelIntervals (fun _ : Fin 1 => c') monotone_const hr)
          (IntSimplex.unit _ 0)) ∧
      s₂.1.2 0 = N.liftGraph i (fun _ z => h z - c) (shiftAngle i) shiftTime s₂.1.1 ∧
      IsCutLift s s₁ s₂ ∧
      (((oriented E).obj (1 : ℕ)).map (longCutFace (zeroIndex 1)).op).app (op ⦋0⦌)
          (StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) s₁) =
        (closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1)).app (op ⦋0⦌) x ∧
      (((oriented E).obj (1 : ℕ)).map (longCutFace (zeroIndex 1)).op).app (op ⦋0⦌)
          (StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) s₂) = q := by
  obtain ⟨p, hp, σ₁, σ₂, hb₁, hb₂, e₁₀, e₁₁, e₂₀, e₂₁, hinv, hpI, hI₁, hG₁, hI₂, hG₂⟩ := hs
  have hlift : ∀ {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌} (h : IsBetween σ),
      familyLift 2 (oriented E) (zeroIndex 1) _ (hasUnitFaceFamily_of_between h) ≫
        closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1) = SSet.yonedaEquiv.symm σ :=
    fun h => familyLift_comp_toCell 2 (oriented E) (zeroIndex 1) _ _
  have v₁₀ := spatial_eq_toCell (hlift hb₁) e₁₀
  have v₁₁ := spatial_eq_of_toCell (hlift hb₁) e₁₁
  have v₂₀ := spatial_eq_of_toCell (hlift hb₂) e₂₀
  have v₂₁ := spatial_eq_of_toCell (hlift hb₂) e₂₁
  let L₁ : IntSimplex 0 1 :=
    (levelIntervals (fun _ : Fin 1 => c') monotone_const hr).spatial fun _ => 0
  let L₂ : IntSimplex 0 1 :=
    mixIntervals (levelIntervals (fun _ : Fin 1 => c') monotone_const hr) (IntSimplex.unit _ 0)
  have hJ₁ : σ₁.1.1 = outerFamily hr L₁ := by
    rw [hI₁, hpI, hI]
    funext k
    fin_cases k <;> refine IntSimplex.ext (funext₂ fun j u => ?_) (funext₂ fun j u => ?_)
    all_goals first
      | exact (segment_self_apply _ j u).1
      | exact (segment_self_apply _ j u).2
  have hJ₂ : σ₂.1.1 = outerFamily hr L₂ := by
    rw [hI₂, hpI, hI, hqI]
    funext k
    fin_cases k
    all_goals first
      | rfl
      | refine IntSimplex.ext (funext₂ fun j u => ?_) (funext₂ fun j u => ?_)
    all_goals simp [mixIntervals, outerFamily, IntSimplex.spatial, levelIntervals]
    all_goals ring
  have hbd : ∀ {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌} {L : IntSimplex 0 1},
      σ.1.1 = outerFamily hr L → ∀ u, (σ.1.1 1).b 0 u ≤ a - r ∧
        b + r ≤ (σ.1.1 1).a (Fin.last _) u := fun h u => by
    rw [h]
    exact outerFamily_bounds hr _ ha hb u
  have hG₁' : σ₁.1.2 0 =
      retimedGraph T (fun u => Real.smoothTransition (u.1 1)) (fun _ => c') σ₁.1.1 f :=
    hG₁.trans (retimeGraph_eq_retimedGraph hT c' _ f)
  obtain ⟨s₁, hs₁I, hs₁G, hl₁⟩ := exists_cutRefinement σ₁ hr hab (fun u => (hbd hJ₁ u).1)
    (fun u => (hbd hJ₁ u).2) fun y hy hnear v => by
      rw [hG₁'] at hy
      obtain ⟨_, ⟨u, z, w, t, d, hz, -, hbox, rfl⟩, rfl⟩ := hy
      have ht := hbox 2
      rw [hJ₁] at ht
      have hTz : T z ∈ Icc (c' - r) (c' + r) := by
        rw [hz]
        have h0 := (convex_Icc (c' - r) (c' + r))
          (show t ∈ Icc (c' - r) (c' + r) from ⟨ht.1.le, ht.2.le⟩)
          (show c' ∈ Icc (c' - r) (c' + r) from ⟨by linarith, by linarith⟩)
          (sub_nonneg.2 (Real.smoothTransition.le_one (u.1 1)))
          (Real.smoothTransition.nonneg (u.1 1)) (by ring)
        simpa only [smul_eq_mul] using h0
      obtain ⟨w', hw', hw0⟩ := exists_sliceVector (hvary₁ z hTz hnear) (v 1)
        ((1 - Real.smoothTransition (u.1 1)) * v 2)
      refine ⟨_, hG₁'.ge ⟨u, z, w', t, v 2, hz, hw', hbox, rfl⟩, rfl, fun k hk => ?_⟩
      fin_cases k
      · exact absurd hk (by decide)
      · simpa using hw0
      · simp
  obtain ⟨s₂, hs₂I, hs₂G, hl₂⟩ := exists_cutRefinement σ₂ hr hab (fun u => (hbd hJ₂ u).1)
    (fun u => (hbd hJ₂ u).2) fun y hy hnear v => by
      rw [hG₂] at hy
      obtain ⟨_, ⟨u, z, w, t, d, hw, hz, hbox, -, rfl⟩, rfl⟩ := hy
      have hd : fderiv ℝ (fun z => h z - c) z = fderiv ℝ h z := fderiv_sub_const _
      obtain ⟨w', hw', hw0⟩ := exists_sliceVector (hvary₂ z (sub_eq_zero.1 hz) hnear) (v 1) 0
      refine ⟨_, hG₂.ge ⟨u, z, w', t, v 2, hw, hz, hbox, hd ▸ hw', rfl⟩, rfl, fun k hk => ?_⟩
      fin_cases k
      · exact absurd hk (by decide)
      · simpa [extendZeroProd] using hw0
      · simp [extendZeroProd]
  have hs₁I' := hs₁I.trans (cutIntervals_eq_cutFamily (hxs := hxs) hJ₁)
  have hs₂I' := hs₂I.trans (cutIntervals_eq_cutFamily (hxs := hxs) hJ₂)
  have hbox : ∀ {s : (((oriented E).obj (1 : ℕ)).obj (op (loopIndex 1 cutSteps))) _⦋1⦌}
      {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌} {h₀ h₁},
      s.1.1 = cutIntervals σ.1.1 hr hab h₀ h₁ → boxFamily s.1.1 = boxFamily σ.1.1 := fun h => by
    rw [h]
    exact boxFamily_cutIntervals _ _ _ _
  refine ⟨s₁, s₂, hs₁I', ?_, hs₂I', ?_,
    ⟨avoidsIntervals_cutRefinement hb₁.avoidsIntervals (congrFun hs₁I 0) hs₁G,
    avoidsIntervals_cutRefinement hb₂.avoidsIntervals (congrFun hs₂I 0) hs₂G, ?_, ?_⟩, ?_, ?_⟩
  · rw [hs₁G, hG₁']
    simp only [retimedGraph, hbox hs₁I]
  · rw [hs₂G, hG₂]
    simp only [NormalFrames.liftGraph, hbox hs₂I]
  · refine eq_of_map_cutFace hr hab _ _
      ((congrArg (fun J k => (J k).spatial fun _ : Fin 1 => (1 : Fin 2)) hs₁I).trans
        (spatial_cutIntervals _ _ _ _ _)) ?_ ?_
    · show (fun k => (s₂.1.1 k).spatial fun _ : Fin 1 => (0 : Fin 2)) =
        fun k => (s₁.1.1 k).spatial fun _ : Fin 1 => (1 : Fin 2)
      rw [hs₁I, hs₂I, spatial_cutIntervals, spatial_cutIntervals]
      exact cutIntervals_congr (congrArg (fun t => t.1.1) (v₂₀.trans v₁₁.symm) :) hr hab _ _ _ _
    · exact (StableStrTuple.spatial_reindex (fun _ : Fin 1 => (1 : Fin 2)) _ s₁).symm.trans
        ((congrArg _ hl₁).trans (v₁₁.trans (v₂₀.symm.trans ((congrArg _ hl₂).symm.trans
          (StableStrTuple.spatial_reindex (fun _ : Fin 1 => (0 : Fin 2)) _ s₂)))))
  · rw [hl₁, hl₂]
    exact ⟨_, _, _, e₁₀, e₁₁, e₂₀, e₂₁, hinv⟩
  · exact (StableStrTuple.spatial_reindex (fun _ : Fin 1 => (0 : Fin 2)) _ s₁).symm.trans
      ((congrArg _ hl₁).trans v₁₀)
  · exact (StableStrTuple.spatial_reindex (fun _ : Fin 1 => (1 : Fin 2)) _ s₂).symm.trans
      ((congrArg _ hl₂).trans v₂₁)

end FusionFieldTheory.Handles.Tower
