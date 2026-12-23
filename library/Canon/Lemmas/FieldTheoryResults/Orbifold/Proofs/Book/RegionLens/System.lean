/-
The tetrahedra of a layering pushed off a lens.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Cells
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Cut
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Shift

/-!
# The system of a layering off a lens

The tetrahedra of a layering, moved by a homeomorphism that fixes their boundaries, lift through
the collapse of the lens.  A face goes to its triangle at the height of its stage, so the faces
at the seam come apart exactly over the triangles under the lens.

## Main definitions

* `FieldTheoryResults.Orbifold.IsLensLift`: the lifted tetrahedra.
* `FieldTheoryResults.Orbifold.lensSystem`: the system off the lens.

## Main results

* `FieldTheoryResults.Orbifold.exists_lensLift`: the tetrahedra lift.
* `FieldTheoryResults.Orbifold.IsLensLift.face_eq`: the faces upstairs.
* `FieldTheoryResults.Orbifold.IsLensLift.cutMate_eq_none_iff`: the free faces.
-/

open Set Function Filter Topology
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.TetraSystem (inward faceWeights)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Of two candidates that are everywhere or nowhere equal, a continuous choice keeps to one. -/
theorem eqOn_of_two_candidates {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
    {D : Set S} (hD : IsPreconnected D) {g g₁ g₂ : S → X} (hg : Continuous g)
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) (hor : ∀ s ∈ D, g s = g₁ s ∨ g s = g₂ s)
    (hne : (∀ s ∈ D, g₁ s ≠ g₂ s) ∨ ∀ s ∈ D, g₁ s = g₂ s) {s₀ : S} (hs₀ : s₀ ∈ D)
    (e : g s₀ = g₁ s₀) : EqOn g g₁ D := by
  intro s hs
  rcases hne with hne | heq
  · refine by_contra fun hn => ?_
    obtain ⟨r, hr, h, h'⟩ := isPreconnected_closed_iff.1 hD _ _ (isClosed_eq hg h₁)
      (isClosed_eq hg h₂) (fun r hr => hor r hr) ⟨s₀, hs₀, e⟩
      ⟨s, hs, (hor s hs).resolve_left hn⟩
    exact hne r hr (h.symm.trans h')
  · exact (hor s hs).elim id fun h => h.trans (heq s hs).symm

/-- The inside of the triangle is preconnected. -/
theorem isPreconnected_pos_triangle :
    IsPreconnected {q : stdSimplex ℝ (Fin 3) | ∀ l, 0 < q l} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have e : Subtype.val '' {q : stdSimplex ℝ (Fin 3) | ∀ l, 0 < q l} =
      stdSimplex ℝ (Fin 3) ∩ {z | ∀ l, 0 < z l} := by
    ext z
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩, fun hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩⟩
  rw [e]
  refine ((convex_stdSimplex ℝ _).inter ?_).isPreconnected
  simp only [ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

section Heights

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)

/-- If one open point of a stage is at the start, its whole triangle is that of the first stage. -/
theorem forall_height_zero {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size}
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) (h : L.height k (L.tri k i q) = 0) :
    L.tri k i = L.tri 0 i ∧ ∀ q' : stdSimplex ℝ (Fin 3), (∀ l, 0 < q' l) →
      L.height k (L.tri k i q') = 0 := by
  obtain ⟨-, -, hkeep⟩ := L.stable_of_height_eq hq (Nat.zero_le k) hk (Or.inr rfl)
    ((L.height_zero _).trans h.symm)
  obtain ⟨e, -, eh⟩ := L.stable_of_keeps (Nat.zero_le k) hk hkeep
  exact ⟨e.symm, fun q' hq' => (eh q' hq').symm.trans (L.height_zero _)⟩

/-- If one open point of a stage is at the end, its whole triangle is that of the last stage. -/
theorem forall_height_one {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size}
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) (h : L.height k (L.tri k i q) = 1) :
    L.tri k i = L.tri L.flips i ∧ ∀ q' : stdSimplex ℝ (Fin 3), (∀ l, 0 < q' l) →
      L.height k (L.tri k i q') = 1 := by
  obtain ⟨-, -, hkeep⟩ := L.stable_of_height_eq hq hk le_rfl (Or.inl rfl)
    (h.trans (L.height_flips _ (L.tri_mem k hk i q hq)).symm)
  obtain ⟨e, -, eh⟩ := L.stable_of_keeps hk le_rfl hkeep
  exact ⟨e, fun q' hq' => (eh q' hq').trans (L.height_flips _ (L.tri_mem _ le_rfl i q' hq'))⟩

/-- A face at the start is a lower one. -/
theorem isLower_of_height_zero (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l)
    (h : L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) = 0) :
    L.IsLower a := by
  refine by_contra fun hl => ?_
  obtain ⟨b, hb⟩ := (eq_lowerFace_or_eq_upperFace (L.order a.1) a.2).resolve_left hl
  rw [show a = (a.1, upperFace (L.order a.1) b) from Prod.ext rfl hb,
    Layering.stageOf_upperFace] at h
  obtain ⟨-, -, hkeep⟩ := L.stable_of_height_eq hq (Nat.zero_le _) a.1.isLt (Or.inr rfl)
    ((L.height_zero _).trans h.symm)
  exact hkeep a.1 (Nat.zero_le _) (Nat.lt_succ_self _) b rfl

/-- A face at the end is an upper one. -/
theorem not_isLower_of_height_one (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l)
    (h : L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) = 1) :
    ¬ L.IsLower a := by
  rintro ⟨b, hb⟩
  rw [show a = (a.1, lowerFace (L.order a.1) b) from Prod.ext rfl hb,
    Layering.stageOf_lowerFace] at h
  obtain ⟨-, -, hkeep⟩ := L.stable_of_height_eq hq a.1.isLt.le le_rfl (Or.inl rfl)
    (h.trans (L.height_flips _ (L.tri_mem _ a.1.isLt.le _ q hq)).symm)
  exact hkeep a.1 le_rfl a.1.isLt b rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] {f : C(Y × Icc (0 : ℝ) 1, M)}
  (hf : IsBookMap U μ f) (htri : ∀ p, ∃ i q, L.tri 0 i q = p)
include hf htri

/-- **The seam is in the boundaries of the tetrahedra.** -/
theorem exists_boundary_cellMap (p : Y) : ∃ (k : Fin L.flips) (y : stdSimplex ℝ (Fin 4)),
    (∃ j, y j = 0) ∧ L.cellMap hf k y = f (p, 0) := by
  obtain ⟨i, q, rfl⟩ := htri p
  set Z := ⋃ a : Fin L.flips × Fin 4, range fun r : stdSimplex ℝ (Fin 3) =>
    L.cellMap hf a.1 (stdSimplex.map a.2.succAbove r)
  suffices h : f (L.tri 0 i q, 0) ∈ Z by
    obtain ⟨a, r, hr⟩ := mem_iUnion.1 h
    exact ⟨a.1, _, ⟨a.2, stdSimplex.map_succAbove_apply_self _ r⟩, hr⟩
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun a => (isCompact_range
    ((L.cellMap hf a.1).continuous.comp (stdSimplex.continuous_map _))).isClosed
  refine (hZ.preimage (f.continuous.comp ((L.tri 0 i).continuous.prodMk continuous_const))
    ).closure_subset_iff.2 (fun r hr => ?_) (Layering.dense_pos_simplex q)
  obtain ⟨a, ha, -⟩ := L.exists_lower 0 i
  refine mem_iUnion.2 ⟨a, r, (L.stagePoint_atFace hf (Nat.zero_le _) ha hr).trans ?_⟩
  exact congrArg (fun t => f (L.tri 0 i r, t)) (Subtype.ext
    ((L.stageHeight_coe (Nat.zero_le _) _).trans (L.height_zero _)))

/-- An inside point moved by a homeomorphism fixing the boundaries is off the seam. -/
theorem time_mem_Ioo_of_open {e : M ≃ₜ M}
    (hfix : ∀ k y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) →
      e (L.cellMap hf k y) = L.cellMap hf k y) {k : Fin L.flips} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ openSimplex) {p : Y} {t : Icc (0 : ℝ) 1} (h : e (L.cellMap hf k y) = f (p, t))
    (hp : p ∈ U) : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hseam : ∀ p' : Y, e (L.cellMap hf k y) ≠ f (p', 0) := fun p' h' => by
    obtain ⟨j, z, ⟨l, hl⟩, hz⟩ := exists_boundary_cellMap L hf htri p'
    rw [← hz, ← hfix j z ⟨l, hl⟩] at h'
    obtain ⟨rfl, rfl⟩ := L.eq_of_open_cellMap hf (fun m => (hy m).ne') (e.injective h')
    exact (hy l).ne' hl
  refine ⟨t.2.1.lt_of_ne' fun e₀ => hseam p ?_, t.2.2.lt_of_ne fun e₁ => hseam (μ p) ?_⟩
  · rwa [show t = 0 from Subtype.ext e₀] at h
  · exact h.trans ((hf.eq_iff p hp _ _ _).2 (Or.inr (Or.inl ⟨e₁, rfl, rfl⟩)))

end Heights

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  {L : Layering Y U μ} {f : C(Y × Icc (0 : ℝ) 1, M)}
  {ρ : Y → ℝ} {χ : ℝ → ℝ} {h : ℝ} {H : IsLensProfile ρ χ h} {hμ : Continuous μ}

variable (hf : IsBookMap U μ f) (e : M ≃ₜ M) in
/-- **The lifted tetrahedra**: a point inside that goes to a point of the book goes upstairs to
the pushed point. -/
def IsLensLift (ℓ : Fin L.flips → C(stdSimplex ℝ (Fin 4), range (lensMap H f hμ))) : Prop :=
  ∀ k, ∀ y ∈ openSimplex, ∀ x, e (L.cellMap hf k y) = f x → ℓ k y = ⟨_, mem_range_self x⟩

variable [CompactSpace Y] [T2Space M] (hf : IsBookMap U μ f) {e : M ≃ₜ M}

omit [T2Space M] in
/-- The range of the pushed book is compact. -/
theorem compactSpace_range_lensMap : CompactSpace (range (lensMap H f hμ)) :=
  isCompact_iff_compactSpace.1 (isCompact_range (lensMap H f hμ).continuous)

section Lift

variable (htri : ∀ p, ∃ i q, L.tri 0 i q = p)
  (hfix : ∀ k y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) →
    e (L.cellMap hf k y) = L.cellMap hf k y)
include htri hfix

/-- **The tetrahedra lift** to the pushed book. -/
theorem exists_lensLift :
    ∃ ℓ : Fin L.flips → C(stdSimplex ℝ (Fin 4), range (lensMap H f hμ)),
      IsLensLift hf e ℓ := by
  obtain ⟨c, hc, hsurj, hfin, huniq⟩ := exists_lensCollapse H hμ hf
  have := compactSpace_range_lensMap (H := H) (hμ := hμ) (f := f)
  have hone : ∀ k, ∀ y ∈ openSimplex, ∀ x x', e (L.cellMap hf k y) = f x' → c x = f x' →
      x = ⟨_, mem_range_self x'⟩ := fun k y hy x x' h' hx =>
    huniq x'.1 x'.2 (time_mem_Ioo_of_open L hf htri hfix hy h') x hx
  let c' : C(range (lensMap H f hμ), M) := (⟨e.symm, e.symm.continuous⟩ : C(M, M)).comp c
  have hc' : ∀ x m, c' x = m → c x = e m := fun x m hx =>
    (e.apply_symm_apply (c x)).symm.trans (congrArg e hx)
  have hsurj' : Surjective c' := fun m => (hsurj (e m)).imp fun x hx =>
    (congrArg e.symm hx).trans (e.symm_apply_apply m)
  have hfin' : ∀ m, (c' ⁻¹' {m}).Finite := fun m =>
    (hfin (e m)).subset fun x hx => hc' x m hx
  have hlift : ∀ k : Fin L.flips, ∃ ℓ : C(stdSimplex ℝ (Fin 4), range (lensMap H f hμ)),
      ∀ y, c' (ℓ y) = L.cellMap hf k y := fun k =>
    exists_cellLift (T := L.system hf) hsurj' hfin' (fun j y hy x x' hx hx' => by
      obtain ⟨z, hz⟩ := hf.surjective (e (L.cellMap hf j y))
      rw [hone j y hy x z hz.symm ((hc' x _ hx).trans hz.symm),
        hone j y hy x' z hz.symm ((hc' x' _ hx').trans hz.symm)]) k
  choose ℓ hℓ using hlift
  exact ⟨ℓ, fun k y hy x hx => hone k y hy _ x hx ((hc' _ _ (hℓ k y)).trans hx)⟩

end Lift

namespace IsLensLift

variable {ℓ : Fin L.flips → C(stdSimplex ℝ (Fin 4), range (lensMap H f hμ))}
  (hℓ : IsLensLift hf e ℓ)
include hℓ

omit [CompactSpace Y] in
/-- The lifts lie over the tetrahedra. -/
theorem collapse_eq {c : C(range (lensMap H f hμ), M)}
    (hc : ∀ x, c ⟨_, mem_range_self x⟩ = f x) (k : Fin L.flips) (y : stdSimplex ℝ (Fin 4)) :
    c (ℓ k y) = e (L.cellMap hf k y) := by
  refine congrFun (Continuous.ext_on dense_openSimplex (c.continuous.comp (ℓ k).continuous)
    (e.continuous.comp (L.cellMap hf k).continuous) fun z hz => ?_) y
  obtain ⟨x, hx⟩ := hf.surjective (e (L.cellMap hf k z))
  exact (congrArg c (hℓ k z hz x hx.symm)).trans ((hc x).trans hx)

/-- A lifted point over a point off the seam is the pushed point. -/
theorem eq_of_time_mem {k : Fin L.flips} {y : stdSimplex ℝ (Fin 4)} {p : Y} {t : Icc (0 : ℝ) 1}
    (h' : e (L.cellMap hf k y) = f (p, t)) (ht : p ∈ U → (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ℓ k y = ⟨_, mem_range_self (p, t)⟩ := by
  obtain ⟨c, hc, -, -, huniq⟩ := exists_lensCollapse H hμ hf
  exact huniq p t ht _ ((hℓ.collapse_eq hf hc k y).trans h')

/-- A lifted point over a point of the seam is on one of the two faces of the lens. -/
theorem eq_or_eq_of_seam {k : Fin L.flips} {y : stdSimplex ℝ (Fin 4)} {p p' : Y} (hp : p ∈ U)
    (h' : μ p = p') (hy : e (L.cellMap hf k y) = f (p', 0)) :
    ℓ k y = ⟨_, mem_range_self (p', 0)⟩ ∨ ℓ k y = ⟨_, mem_range_self (p, 1)⟩ := by
  obtain ⟨c, hc, -, -, -⟩ := exists_lensCollapse H hμ hf
  obtain ⟨⟨r, u⟩, hr⟩ := (ℓ k y).2
  have e₁ : ℓ k y = ⟨_, mem_range_self (r, u)⟩ := Subtype.ext hr.symm
  have e₂ : f (r, u) = f (p', 0) := by rw [← hc, ← e₁, hℓ.collapse_eq hf hc, hy]
  have hp' : p' ∈ U := h' ▸ hf.mapsTo hp
  rw [e₁]
  rcases (hf.eq_iff p' hp' r 0 u).1 e₂.symm with ⟨rfl, rfl⟩ | ⟨h₁, -, -⟩ | ⟨-, h₂, h₃⟩
  · exact Or.inl rfl
  · exact absurd h₁ zero_ne_one
  · obtain rfl : u = 1 := Subtype.ext h₂
    obtain rfl : p = r := hf.eq_of_map_eq hp (h₃.trans h'.symm)
    exact Or.inr rfl

/-- **The lifts cover the pushed book.** -/
theorem exists_eq (x : range (lensMap H f hμ)) : ∃ k y, ℓ k y = x := by
  obtain ⟨-, z, rfl⟩ := x
  suffices hz : (⟨_, mem_range_self z⟩ : range (lensMap H f hμ)) ∈ ⋃ k, range (ℓ k) by
    simpa using hz
  have hc : Continuous fun z => (⟨_, mem_range_self z⟩ : range (lensMap H f hμ)) :=
    (lensMap H f hμ).continuous.subtype_mk _
  have hd : Dense (U ×ˢ ((↑) ⁻¹' Ioo (0 : ℝ) 1 : Set (Icc (0 : ℝ) 1))) := by
    refine hf.dense.prod fun t => ?_
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
      Subtype.image_preimage_coe, inter_eq_right.2 Ioo_subset_Icc_self,
      closure_Ioo zero_lt_one.ne]
    exact t.2
  refine ((isClosed_iUnion_of_finite fun k => (isCompact_range (ℓ k).continuous).isClosed
    ).preimage hc).closure_subset_iff.2 (fun w hw => ?_) (hd z)
  obtain ⟨k, y, hy⟩ := (L.system hf).cell_surjective (e.symm (f w))
  refine mem_iUnion.2 ⟨k, y, hℓ.eq_of_time_mem hf (p := w.1) (t := w.2) ?_ fun _ => hw.2⟩
  exact (congrArg e hy).trans (e.apply_symm_apply _)

variable {S : Fin L.flips → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {τ : Fin L.flips × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {d : Fin L.flips × Fin 4 → ℝ} (hT : L.IsTimed hf S e τ d)
include hT

omit [CompactSpace Y] in
/-- The middle of a face goes to its triangle at the height of the face. -/
theorem face_centre (a : Fin L.flips × Fin 4) :
    ℓ a.1 (stdSimplex.map a.2.succAbove stdSimplex.barycenter) =
      ⟨_, mem_range_self (L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter,
        L.stageHeight (L.stageOf a).1
          (L.tri (L.stageOf a).1 (L.stageOf a).2 stdSimplex.barycenter))⟩ := by
  set q := (stdSimplex.barycenter : stdSimplex ℝ (Fin 3))
  set p := L.tri (L.stageOf a).1 (L.stageOf a).2 q
  have hq : (q : Fin 3 → ℝ) = faceWeights 0 0 := by
    funext i
    show (Fintype.card (Fin 3) : ℝ)⁻¹ = _
    fin_cases i <;> simp [faceWeights]
  let G : Filter ℝ := 𝓝[Ioi 0] 0
  have hd := (hT.reach a).1.le
  have htend : Tendsto (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) G
      (𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), (0 : ℝ))) :=
    tendsto_nhdsWithin_iff.2 ⟨(((by fun_prop : Continuous fun s : ℝ =>
      ((0 : ℝ), (0 : ℝ), s))).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => hs.le⟩
  have hsolid : ∀ᶠ s in G, inward a.2 0 0 s ∈ MoveBall.solid ∧
      Cell.simplexPoint (inward a.2 0 0 s) ∈ openSimplex := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))]
      with s (h₀ : 0 < s) (h₁ : s < 1)
    have hin := Cell.inward_mem_solid a.2 (u := 0) (v := 0) (by norm_num) h₀.le h₁.le
    refine ⟨hin, fun i => ?_⟩
    rw [Cell.simplexPoint_apply hin, TetraSystem.bary_inward a.2 (0, 0, s)]
    rcases Fin.eq_self_or_eq_succAbove a.2 i with rfl | ⟨m, rfl⟩
    · rw [Fin.insertNth_apply_same]
      linarith
    · rw [Fin.insertNth_apply_succAbove]
      fin_cases m <;> simp [faceWeights] <;> linarith
  have hL : Tendsto (fun s : ℝ => ℓ a.1 (Cell.simplexPoint (inward a.2 0 0 s))) G
      (𝓝 (ℓ a.1 (stdSimplex.map a.2.succAbove q))) := by
    have hin₀ := Cell.inward_mem_solid a.2 (u := 0) (v := 0) (s := 0) (by norm_num) le_rfl
      zero_le_one
    have e₀ : Cell.simplexPoint (inward a.2 0 0 0) = stdSimplex.map a.2.succAbove q := by
      refine stdSimplex.ext (funext fun i => ?_)
      rw [Cell.simplexPoint_apply hin₀, TetraSystem.bary_inward_face, ← hq]
      rcases Fin.eq_self_or_eq_succAbove a.2 i with rfl | ⟨m, rfl⟩
      · rw [Fin.insertNth_apply_same]
        exact (stdSimplex.map_succAbove_apply_self _ q).symm
      · rw [Fin.insertNth_apply_succAbove]
        exact (stdSimplex.map_succAbove_apply _ q m).symm
    rw [← e₀]
    refine ((ℓ a.1).continuous.tendsto _).comp ((Cell.continuousOn_simplexPoint _ hin₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, hsolid.mono fun s h => h.1⟩))
    exact ((by unfold TetraSystem.inward; fun_prop :
      Continuous fun s : ℝ => inward a.2 0 0 s).tendsto 0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun s : ℝ => (⟨_, mem_range_self (p, projIcc 0 1 zero_le_one
      (τ a (0, 0, s)))⟩ : range (lensMap H f hμ))) G
      (𝓝 ⟨_, mem_range_self (p, L.stageHeight (L.stageOf a).1 p)⟩) := by
    have h₀ : τ a ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = L.faceLevel a := by
      rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ × ℝ) from rfl,
        (hT.time_near a).self_of_nhds]
      simp
    have hτ := ((hT.contDiffAt_time a 0 ⟨le_rfl, hd⟩).self_of_nhds.continuousAt.tendsto).comp
      (htend.mono_right nhdsWithin_le_nhds)
    rw [h₀] at hτ
    rw [show L.stageHeight (L.stageOf a).1 p = projIcc 0 1 zero_le_one (L.faceLevel a) from
      Subtype.ext (by rw [L.stageHeight_coe (L.stageOf_le a),
        projIcc_of_mem _ (L.faceLevel_mem a)]; rfl)]
    exact (((lensMap H f hμ).continuous.subtype_mk mem_range_self).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds ((continuous_projIcc.tendsto _).comp hτ))
  refine tendsto_nhds_unique (hL.congr' ?_) hR
  filter_upwards [hsolid, htend.eventually (hT.face a 0 ⟨le_rfl, hd⟩)] with s hs hs'
  have e' := hs' q hq
  exact hℓ a.1 _ hs.2 _ ((congrArg e (Cell.chart_eq_cell (L.system hf) a.1 _)).symm.trans e')

variable (hρ : ∀ i, (∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) → 0 < ρ (L.tri 0 i q)) ∨
  ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) → ρ (L.tri 0 i q) = 0)
include hρ

/-- **A face goes to its triangle at the height of its stage.** -/
theorem face_eq (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    ℓ a.1 (stdSimplex.map a.2.succAbove q) =
      ⟨_, mem_range_self (L.tri (L.stageOf a).1 (L.stageOf a).2 q,
        L.stageHeight (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q))⟩ := by
  set k := (L.stageOf a).1
  set i := (L.stageOf a).2
  have hk : k ≤ L.flips := L.stageOf_le a
  have hU : ∀ (j : ℕ), j ≤ L.flips → ∀ (i' : Fin L.size) (r : stdSimplex ℝ (Fin 3)),
      (∀ l, 0 < r l) → L.tri j i' r ∈ U := fun j hj i' r hr => L.tri_mem j hj i' r hr
  have hbook : ∀ r : stdSimplex ℝ (Fin 3), e (L.cellMap hf a.1 (stdSimplex.map a.2.succAbove r)) =
      f (L.tri k i r, L.stageHeight k (L.tri k i r)) := fun r =>
    (hT.fixed a.1 _ ⟨a.2, stdSimplex.map_succAbove_apply_self _ r⟩).trans (L.cellMap_face hf a r)
  have hcoe : ∀ r, (L.stageHeight k (L.tri k i r) : ℝ) = L.height k (L.tri k i r) :=
    fun r => L.stageHeight_coe hk _
  have hone : ∀ (j : ℕ) (i' : Fin L.size) (t : Icc (0 : ℝ) 1), Continuous fun r =>
      (⟨_, mem_range_self (L.tri j i' r, t)⟩ : range (lensMap H f hμ)) := fun j i' t =>
    ((lensMap H f hμ).continuous.comp
      ((L.tri j i').continuous.prodMk continuous_const)).subtype_mk _
  have hg : Continuous fun r => ℓ a.1 (stdSimplex.map a.2.succAbove r) :=
    (ℓ a.1).continuous.comp (stdSimplex.continuous_map _)
  by_cases h₀ : L.height k (L.tri k i q) = 0
  · obtain ⟨et, hh⟩ := forall_height_zero L hk hq h₀
    have hs : ∀ r : stdSimplex ℝ (Fin 3), (∀ l, 0 < r l) →
        L.stageHeight k (L.tri k i r) = 0 := fun r hr => Subtype.ext ((hcoe r).trans (hh r hr))
    have hμ' : ∀ r, μ (L.tri L.flips (L.closing.symm i) r) = L.tri k i r := fun r => by
      rw [L.tri_closing, L.closing.apply_symm_apply, et]
    have key := eqOn_of_two_candidates isPreconnected_pos_triangle hg (hone k i 0)
      (hone L.flips (L.closing.symm i) 1) (fun r hr => hℓ.eq_or_eq_of_seam hf
        (hU _ le_rfl _ r hr) (hμ' r) (by rw [hbook, hs r hr])) ?_ (s₀ := stdSimplex.barycenter)
      Layering.barycenter_pos (by rw [hℓ.face_centre hf hT, hs _ Layering.barycenter_pos])
    · exact (key hq).trans (by rw [hs q hq])
    · refine (hρ i).imp (fun hp r hr e' => ?_) fun hz r hr => ?_
      · rcases (lensMap_eq_iff H hμ hf (hU k hk i r hr) _ _ _).1 (congrArg Subtype.val e') with
          ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, -, -, e⟩
        · exact zero_ne_one (congrArg Subtype.val e)
        · exact zero_ne_one e
        · rw [et] at e
          exact (hp r hr).ne' e
      · exact Subtype.ext ((lensMap_eq_iff H hμ hf (hU k hk i r hr) _ _ _).2
          (Or.inr (Or.inr ⟨rfl, rfl, hμ' r, by rw [et]; exact hz r hr⟩)))
  by_cases h₁ : L.height k (L.tri k i q) = 1
  · obtain ⟨et, hh⟩ := forall_height_one L hk hq h₁
    have hs : ∀ r : stdSimplex ℝ (Fin 3), (∀ l, 0 < r l) →
        L.stageHeight k (L.tri k i r) = 1 := fun r hr => Subtype.ext ((hcoe r).trans (hh r hr))
    have hμ' : ∀ r, μ (L.tri k i r) = L.tri 0 (L.closing i) r := fun r => by
      rw [et, L.tri_closing]
    have key := eqOn_of_two_candidates isPreconnected_pos_triangle hg (hone k i 1)
      (hone 0 (L.closing i) 0) (fun r hr => (hℓ.eq_or_eq_of_seam hf
        (hU k hk i r hr) (hμ' r) (by
          rw [hbook, hs r hr, hf.eq_iff _ (hU k hk i r hr)]
          exact Or.inr (Or.inl ⟨rfl, rfl, hμ' r⟩))).symm) ?_ (s₀ := stdSimplex.barycenter)
      Layering.barycenter_pos (by rw [hℓ.face_centre hf hT, hs _ Layering.barycenter_pos])
    · exact (key hq).trans (by rw [hs q hq])
    · refine (hρ (L.closing i)).imp (fun hp r hr e' => ?_) fun hz r hr => ?_
      · rcases (lensMap_eq_iff H hμ hf (hU k hk i r hr) _ _ _).1 (congrArg Subtype.val e') with
          ⟨-, e⟩ | ⟨-, -, -, e⟩ | ⟨e, -⟩
        · exact one_ne_zero (congrArg Subtype.val e)
        · exact (hp r hr).ne' e
        · exact one_ne_zero e
      · exact Subtype.ext ((lensMap_eq_iff H hμ hf (hU k hk i r hr) _ _ _).2
          (Or.inr (Or.inl ⟨rfl, rfl, hμ' r, hz r hr⟩)))
  refine hℓ.eq_of_time_mem hf (hbook q) fun _ => ?_
  rw [hcoe]
  exact ⟨(L.height_mem hk _).1.lt_of_ne' h₀, (L.height_mem hk _).2.lt_of_ne h₁⟩

/-- Two glued faces agree everywhere or nowhere upstairs; they differ only at the seam. -/
theorem agree_or (a b : Fin L.flips × Fin 4) (hab : L.partner a = b) :
    (∀ q : stdSimplex ℝ (Fin 3),
      ℓ a.1 (stdSimplex.map a.2.succAbove q) = ℓ b.1 (stdSimplex.map b.2.succAbove q)) ∨
    ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
      ℓ a.1 (stdSimplex.map a.2.succAbove q) ≠ ℓ b.1 (stdSimplex.map b.2.succAbove q) := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨hn₀, hn₁⟩ := hn
  -- an unequal open point
  obtain ⟨q₀, hq₀, hne⟩ : ∃ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) ∧
      ℓ a.1 (stdSimplex.map a.2.succAbove q) ≠ ℓ b.1 (stdSimplex.map b.2.succAbove q) := by
    by_contra hall
    push Not at hall
    refine hn₀ fun q => congrFun (Continuous.ext_on Layering.dense_pos_simplex
      ((ℓ a.1).continuous.comp (stdSimplex.continuous_map _))
      ((ℓ b.1).continuous.comp (stdSimplex.continuous_map _)) hall) q
  push Not at hn₁
  obtain ⟨q₁, hq₁, heq⟩ := hn₁
  have hU : ∀ (c : Fin L.flips × Fin 4) (q : stdSimplex ℝ (Fin 3)), (∀ l, 0 < q l) →
      L.tri (L.stageOf c).1 (L.stageOf c).2 q ∈ U := fun c q hq =>
    L.tri_mem _ (L.stageOf_le c) _ q hq
  have hstage : ∀ q, f (L.tri (L.stageOf a).1 (L.stageOf a).2 q,
      L.stageHeight (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q)) =
      f (L.tri (L.stageOf b).1 (L.stageOf b).2 q,
      L.stageHeight (L.stageOf b).1 (L.tri (L.stageOf b).1 (L.stageOf b).2 q)) := fun q =>
    ((L.cellMap_face hf a q).symm.trans (L.cellMap_partner hf a q)).trans
      (hab ▸ L.cellMap_face hf b q)
  rw [hℓ.face_eq hf hT hρ a hq₀, hℓ.face_eq hf hT hρ b hq₀, Ne, Subtype.mk.injEq,
    lensMap_eq_iff H hμ hf (hU a q₀ hq₀)] at hne
  rw [hℓ.face_eq hf hT hρ a hq₁, hℓ.face_eq hf hT hρ b hq₁, Subtype.mk.injEq,
    lensMap_eq_iff H hμ hf (hU a q₁ hq₁)] at heq
  simp only [L.stageHeight_coe (L.stageOf_le a), L.stageHeight_coe (L.stageOf_le b)] at hne heq
  rcases (hf.eq_iff _ (hU a q₀ hq₀) _ _ _).1 (hstage q₀) with e₀ | ⟨ea, eb, e₀⟩ | ⟨ea, eb, e₀⟩
  · exact hne (Or.inl e₀)
  all_goals rw [L.stageHeight_coe (L.stageOf_le _)] at ea eb
  · obtain ⟨-, ha⟩ := forall_height_one L (L.stageOf_le a) hq₀ ea
    obtain ⟨et, hb⟩ := forall_height_zero L (L.stageOf_le b) hq₀ eb
    rcases heq with ⟨e₁, e₂⟩ | ⟨-, -, -, hz⟩ | ⟨h', -⟩
    · have e₂' := congrArg Subtype.val e₂
      rw [L.stageHeight_coe (L.stageOf_le a), L.stageHeight_coe (L.stageOf_le b), ha q₁ hq₁,
        hb q₁ hq₁] at e₂'
      exact one_ne_zero e₂'
    · rw [et] at hz
      refine hne (Or.inr (Or.inl ⟨ea, eb, e₀, ?_⟩))
      rw [et]
      exact ((hρ (L.stageOf b).2).resolve_left fun hp => (hp q₁ hq₁).ne' hz) q₀ hq₀
    · exact one_ne_zero ((ha q₁ hq₁).symm.trans h')
  · obtain ⟨et, ha⟩ := forall_height_zero L (L.stageOf_le a) hq₀ ea
    obtain ⟨-, hb⟩ := forall_height_one L (L.stageOf_le b) hq₀ eb
    rcases heq with ⟨e₁, e₂⟩ | ⟨h', -⟩ | ⟨-, -, -, hz⟩
    · have e₂' := congrArg Subtype.val e₂
      rw [L.stageHeight_coe (L.stageOf_le a), L.stageHeight_coe (L.stageOf_le b), ha q₁ hq₁,
        hb q₁ hq₁] at e₂'
      exact zero_ne_one e₂'
    · exact zero_ne_one ((ha q₁ hq₁).symm.trans h')
    · rw [et] at hz
      refine hne (Or.inr (Or.inr ⟨ea, eb, e₀, ?_⟩))
      rw [et]
      exact ((hρ (L.stageOf a).2).resolve_left fun hp => (hp q₁ hq₁).ne' hz) q₀ hq₀

/-- **The free faces upstairs**: those at the seam over the lens. -/
theorem cutMate_eq_none_iff (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) : cutMate (L.system hf) ℓ a = none ↔
      L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) = 0 ∧
          0 < ρ (L.tri (L.stageOf a).1 (L.stageOf a).2 q) ∨
        L.height (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q) = 1 ∧
          0 < ρ (μ (L.tri (L.stageOf a).1 (L.stageOf a).2 q)) := by
  set p := L.tri (L.stageOf a).1 (L.stageOf a).2 q
  set b := L.partner a with hb
  have hmate : cutMate (L.system hf) ℓ a = none ↔
      ℓ a.1 (stdSimplex.map a.2.succAbove q) ≠ ℓ b.1 (stdSimplex.map b.2.succAbove q) := by
    rcases hℓ.agree_or hf hT hρ a b rfl with he | he
    · have hs : cutMate (L.system hf) ℓ a = some b :=
        cutMate_eq_some_iff.2 ⟨rfl, he⟩
      simp only [hs, he q, ne_eq, not_true, reduceCtorEq]
    · refine ⟨fun _ => he q hq, fun _ => Option.eq_none_iff_forall_ne_some.2 fun c hc => ?_⟩
      obtain ⟨h₁, h₂⟩ := cutMate_eq_some_iff.1 hc
      obtain rfl : b = c := Option.some.inj h₁
      exact he q hq (h₂ q)
  have hpU : p ∈ U := L.tri_mem _ (L.stageOf_le a) _ q hq
  have hstage : f (p, L.stageHeight (L.stageOf a).1 p) =
      f (L.tri (L.stageOf b).1 (L.stageOf b).2 q,
      L.stageHeight (L.stageOf b).1 (L.tri (L.stageOf b).1 (L.stageOf b).2 q)) :=
    ((L.cellMap_face hf a q).symm.trans (L.cellMap_partner hf a q)).trans
      (L.cellMap_face hf b q)
  rw [hmate, hℓ.face_eq hf hT hρ a hq, hℓ.face_eq hf hT hρ b hq, Ne, Subtype.mk.injEq,
    lensMap_eq_iff H hμ hf hpU]
  have ha' := L.stageHeight_coe (L.stageOf_le a) p
  have hb' := L.stageHeight_coe (L.stageOf_le b) (L.tri (L.stageOf b).1 (L.stageOf b).2 q)
  have hside := (L.partner_spec a).2.2
  constructor
  · intro hn
    rcases (hf.eq_iff p hpU _ _ _).1 hstage with e₀ | ⟨ea, eb, e₀⟩ | ⟨ea, eb, e₀⟩
    · exact absurd (Or.inl e₀) hn
    · refine Or.inr ⟨ha'.symm.trans ea, (H.height_mem _).1.lt_of_ne fun hz => hn ?_⟩
      exact Or.inr (Or.inl ⟨ea, eb, e₀, e₀ ▸ hz.symm⟩)
    · refine Or.inl ⟨ha'.symm.trans ea, (H.height_mem _).1.lt_of_ne fun hz => hn ?_⟩
      exact Or.inr (Or.inr ⟨ea, eb, e₀, hz.symm⟩)
  · rintro (⟨h₀, hpos⟩ | ⟨h₁, hpos⟩) (⟨e₁, e₂⟩ | ⟨ea, eb, e₀, hz⟩ | ⟨ea, eb, e₀, hz⟩)
    · refine absurd (isLower_of_height_zero L a hq h₀)
        (hside.1 (isLower_of_height_zero L b hq ?_))
      rw [← hb', ← e₂, ha', h₀]
    · exact zero_ne_one (h₀.symm.trans (ha'.symm.trans ea))
    · exact hpos.ne' hz
    · refine not_isLower_of_height_one L b hq ?_
        (hside.2 (not_isLower_of_height_one L a hq h₁))
      rw [← hb', ← e₂, ha', h₁]
    · exact hpos.ne' (e₀ ▸ hz)
    · exact zero_ne_one ((ha'.symm.trans ea).symm.trans h₁)

/-- **The system of the pushed book.** -/
def lensSystem :
    TetraSystem (range (lensMap H f hμ)) (cutSet (L.system hf) ℓ) :=
  cutSystem (show ∀ (k : Fin L.flips) (y : stdSimplex ℝ (Fin 4)),
      ((⟨e.symm, e.symm.continuous⟩ : C(M, M)).comp (exists_lensCollapse H hμ hf).choose) (ℓ k y) =
        L.cellMap hf k y from fun k y =>
      (congrArg e.symm (hℓ.collapse_eq hf (exists_lensCollapse H hμ hf).choose_spec.1 k y)).trans
        (e.symm_apply_apply _))
    (fun a b hab => hℓ.agree_or hf hT hρ a b (Option.some.inj hab)) (hℓ.exists_eq hf)

end IsLensLift

end FieldTheoryResults.Orbifold

end
