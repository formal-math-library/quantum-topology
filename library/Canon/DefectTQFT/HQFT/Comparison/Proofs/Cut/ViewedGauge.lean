/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Meridian
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.ViewerPlace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.PathClasses

/-!
# The gauge that reads a map as it is seen by the viewer

A map of a space over the manifold of a filling that is homotopic to the map of the filling off
the graph has, with any paths to the base point, the degrees of the map seen by the viewer after a
gauge.  On the cut book of a presentation the meridians and the high line then give the two ends
the labels of the rows.

## Main results

* `FurtherProofs.HQFTComparison.exists_gauge_eq_mapDegree`: the gauge.
* `FurtherProofs.HQFTComparison.topAt_slot`: the label at the slot where an arc starts.
* `FurtherProofs.HQFTComparison.exists_gauge_viewedBook`: the rows of the cut book seen by the
  viewer.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT HQFT.StateSum
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open DefectTQFT.SurgeryHQFT.OpenBook
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- A path over points off the graph is a path off the graph. -/
theorem exists_placedPath {W : Type} [TopologicalSpace W] {g : C(W, P.bare.W)} {u v : W}
    (q : Path u v) (h : ∀ t, g (q t) ∈ P.graph.supportᶜ) (u' v' : ↥P.graph.supportᶜ)
    (hu : g u = u') (hv : g v = v') : ∃ q' : Path u' v', ∀ t, g (q t) = q' t :=
  ⟨⟨⟨fun t => ⟨g (q t), h t⟩, by fun_prop⟩, Subtype.ext (by simp [hu]),
    Subtype.ext (by simp [hv])⟩, fun _ => rfl⟩

/-- **With a gauge a map homotopic off the graph to that of a filling is the map that it is
homotopic to.** -/
theorem exists_gauge_eq_mapDegree {W : Type} [TopologicalSpace W] (γ : ∀ z, Path x z)
    (hγ : γ x = Path.refl x) (g : C(W, P.bare.W)) (f : C(W, X)) (η : ∀ p, Path (f p) x)
    (H : (f.restrict (supportFree P g)).Homotopy (pulledMap P g))
    {g' : C(↥P.graph.supportᶜ, X)} (K : P.map.Homotopy g') :
    ∃ m : W → G,
      (∀ y : supportFree P g, m y = (pathClass φ γ (η y))⁻¹ * pathClass φ γ (H.evalAt y) *
        pathClass φ γ (K.evalAt ⟨g y, y.2⟩)) ∧
      ∀ {u v : W} (q : Path u v) {u' v' : ↥P.graph.supportᶜ} (q' : Path u' v'),
        (∀ t, g (q t) = q' t) →
          ((holonomyDegree φ f η).gauge m).deg q = (mapDegree φ γ g').deg q' := by
  classical
  refine ⟨fun p => if hp : p ∈ supportFree P g then (pathClass φ γ (η p))⁻¹ *
    pathClass φ γ (H.evalAt ⟨p, hp⟩) * pathClass φ γ (K.evalAt ⟨g p, hp⟩) else 1,
    fun y => dif_pos y.2, fun {u v} q {u' v'} q' hq => ?_⟩
  have hS : ∀ t, q t ∈ supportFree P g := fun t => by
    show g (q t) ∈ P.graph.supportᶜ
    rw [hq t]
    exact (q' t).2
  have hu : u ∈ supportFree P g := q.source ▸ hS 0
  have hv : v ∈ supportFree P g := q.target ▸ hS 1
  have eu : (⟨g u, hu⟩ : ↥P.graph.supportᶜ) = u' :=
    Subtype.ext (by simpa using hq 0)
  have ev : (⟨g v, hv⟩ : ↥P.graph.supportᶜ) = v' :=
    Subtype.ext (by simpa using hq 1)
  subst eu ev
  let qS : Path (⟨u, hu⟩ : supportFree P g) ⟨v, hv⟩ :=
    ⟨⟨fun t => ⟨q t, hS t⟩, by fun_prop⟩, Subtype.ext q.source, Subtype.ext q.target⟩
  have h₁ := mapDegree_mul_evalAt φ γ H qS
  have h₂ := mapDegree_mul_evalAt φ γ K q'
  rw [← pathClass_eq_mapDegree φ γ (f.restrict (supportFree P g)) (q.map f.continuous) qS
      fun _ => rfl,
    show (mapDegree φ γ (pulledMap P g)).deg qS = (mapDegree φ γ P.map).deg q' from
      (pathClass_eq_mapDegree φ γ (pulledMap P g) (qS.map (pulledMap P g).continuous) qS
        fun _ => rfl).symm.trans (pathClass_eq_mapDegree φ γ P.map _ q' fun t =>
          congrArg P.map (Subtype.ext (hq t)))] at h₁
  rw [PathDegree.gauge_deg, dif_pos hu, dif_pos hv]
  show _ * holonomy φ f (η u) (η v) q * _ = _
  rw [holonomy, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm]
  set a := pathClass φ γ (η u)
  set b := pathClass φ γ (η v)
  set K₁ := pathClass φ γ (H.evalAt ⟨u, hu⟩)
  set L₁ := pathClass φ γ (K.evalAt ⟨g u, hu⟩)
  calc _ = L₁⁻¹ * K₁⁻¹ * (pathClass φ γ (q.map f.continuous) *
        pathClass φ γ (H.evalAt ⟨v, hv⟩)) * pathClass φ γ (K.evalAt ⟨g v, hv⟩) := by group
    _ = _ := by rw [h₁, ← mul_assoc, inv_mul_cancel_right, mul_assoc, h₂, inv_mul_cancel_left]

/-- **The labels above the word on the slots of a coupon.** -/
theorem getElem?_layerTop_firstSlot {l : ℕ} (shift : Fin P.graph.coupons → G) :
    ∀ (segs : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin l)))) (a : P.graph.Arc),
      Sum.inl a.1 ∈ segs →
        (layerTop P.drawnInputs shift segs)[P.firstSlot segs a.1 + a.2]? =
          some (shift a.1 * P.colouring.inElem a.1 a.2, Sum.inl a)
  | [], _, h => by simp at h
  | .inl c :: r, a, h => by
    by_cases hc : c = a.1
    · subst hc
      rw [Filling.firstSlot, if_pos rfl, Nat.zero_add, layerTop,
        List.getElem?_append_left (by simp [Filling.length_drawnInputs])]
      simp [Filling.drawnInputs, Colouring.inputs, moveLabel]
    · rw [Filling.firstSlot, if_neg hc, layerTop, List.getElem?_append_right
        (by simp [Filling.length_drawnInputs]; omega),
        ← getElem?_layerTop_firstSlot shift r a (by simpa [Ne.symm hc] using h)]
      simp [Filling.length_drawnInputs, Nat.add_assoc]
  | .inr b :: r, a, h => by
    rw [Filling.firstSlot, layerTop, Nat.add_assoc, Nat.add_comm 1]
    simpa using getElem?_layerTop_firstSlot shift r a (by simpa using h)

/-- **The label at the slot where an arc starts.** -/
theorem topAt_slot (Q : SurgeryPresentation P) (a : P.graph.Arc) :
    (Q.topAt (Q.slot a)).1 = Q.shift a.1 * P.colouring.inElem a.1 a.2 := by
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 (Q.segments_perm.mem_iff.2 (List.mem_finRange a.1))
  rw [Sum.getLeft?_eq_some_iff] at e
  have h := getElem?_layerTop_firstSlot Q.shift Q.segments a (e ▸ ho)
  rw [← Q.slot_eq, List.getElem?_eq_getElem (by rw [Q.length_eq]; exact Fin.isLt _)] at h
  exact congrArg Prod.fst (Option.some_injective _ h)

/-- A point of the band away from the slots is on the page. -/
theorem mem_page_of_band {n : ℕ} {p : ℂ} (h₁ : p.re ≤ n - 1 / 2) (h₂ : -1 ≤ p.re)
    (h₃ : |p.im| ≤ 1) (h₄ : ∀ k : Fin n, 1 / 20 ≤ ‖p - k.val‖) : p ∈ page n :=
  ⟨(norm_add_nine_lt_of_safe h₁ h₂ h₃).le, h₄⟩

/-- **The cut book seen by the viewer**: on points off the graph the gauge gives the degrees of
the viewed map, and the two ends of the book have the labels of the rows after a second gauge,
which is the path to the base point at the bottom. -/
theorem exists_gauge_viewedBook (Q : SurgeryPresentation P) (γ : ∀ z, Path x z)
    (hγ : γ x = Path.refl x) (f : C(CutBook Q.word Q.layout.rects, X))
    (η : ∀ p, Path (f p) x)
    (H : (f.restrict (supportFree P (bookPlace Q))).Homotopy (pulledMap P (bookPlace Q))) :
    ∃ m m' : CutBook Q.word Q.layout.rects → G,
      (∀ y : supportFree P (bookPlace Q), m y = (pathClass φ γ (η y))⁻¹ *
        pathClass φ γ (H.evalAt y) * pathClass φ γ (Q.homotopy.evalAt ⟨bookPlace Q y, y.2⟩)) ∧
      (∀ {u v} (q : Path u v) {u' v' : ↥P.graph.supportᶜ} (q' : Path u' v'),
        (∀ t, bookPlace Q (q t) = q' t) →
          ((holonomyDegree φ f η).gauge m).deg q = (mapDegree φ γ Q.viewed).deg q') ∧
      IsRowLabelledAt Q.word ((((holonomyDegree φ f η).gauge m).gauge m').comap
        (pageFront Q.word Q.layout.rects)) (fun i => (Q.topAt i).1) Q.slotDegree ∧
      (IsRowLabelledAt Q.word ((((holonomyDegree φ f η).gauge m).gauge m').comap
        (pageBack Q.word Q.layout.rects)) (fun i => (Q.bottomAt i).1)
          fun j => Q.slotDegree ((Braid.strandPerm Q.word).symm j)) ∧
      m' (pageFront Q.word Q.layout.rects (vertexPt .bottom)) =
        (((holonomyDegree φ f η).gauge m).comap (pageFront Q.word Q.layout.rects)).deg
          (bottomPath Q.slots) := by
  obtain ⟨m, hm, hdeg⟩ := exists_gauge_eq_mapDegree γ hγ (bookPlace Q) f η H Q.homotopy
  suffices hcm : _ ∧ _ by
    obtain ⟨m', h₁, h₂, h₃⟩ := Q.exists_gauge_cutBook ((holonomyDegree φ f η).gauge m) hcm.1 hcm.2
    exact ⟨m, m', hm, hdeg, h₁, h₂, h₃⟩
  refine ⟨fun a {u v} col τ hc => ?_, fun a => ?_⟩
  · have ha : (a.val : ℝ) + 1 ≤ Q.slots := by exact_mod_cast a.isLt
    have h := fun s => exists_bookPlace_high Q
      (y := (⟨-Complex.I, neg_I_mem_page a⟩, τ s))
      ⟨by simp, by simp; linarith [(a.val.cast_nonneg : (0 : ℝ) ≤ a.val)]⟩ (by simp)
    obtain ⟨q', hq'⟩ := exists_placedPath (g := bookPlace Q) col (fun s => hc s ▸ (h s).1)
      ⟨_, (h 0).1⟩ ⟨_, (h 1).1⟩ (congrArg (bookPlace Q) (col.source.symm.trans (hc 0)))
      (congrArg (bookPlace Q) (col.target.symm.trans (hc 1)))
    rw [hdeg col q' hq']
    refine mapDegree_eq_one_of_const φ γ _ q' (z := x) fun s => ?_
    rw [show q' s = ⟨_, (h s).1⟩ from Subtype.ext ((hq' s).symm.trans (congrArg _ (hc s)))]
    exact (h s).2
  · obtain ⟨p', a', ha', hp', hφ⟩ := Q.meridian a
    obtain rfl : Q.topAt a = a' := by
      rw [List.getElem?_eq_getElem (by rw [Q.length_eq]; exact a.isLt)] at ha'
      exact Option.some_injective _ ha'
    let t : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
    let g : C(punctured Q.slots, CutBook Q.word Q.layout.rects) :=
      (cutQuot Q.word Q.layout.rects).comp ⟨fun p => (toPage Q.slots p, t), by fun_prop⟩
    refine ⟨t, _, _, (slotPath a (1 / 4) (by norm_num) le_rfl).map g.continuous,
      fun _ => rfl, ?_⟩
    have hcoe : ∀ s : I, (toPage Q.slots (slotPath a (1 / 4) (by norm_num) le_rfl s) : ℂ) =
        slotLoop a s := fun s => by
      obtain ⟨⟨e₁, e₂, e₃⟩, e₄⟩ := slotLoopAt_facts a (ρ := 1 / 4) (by norm_num) le_rfl s.2
      refine (toPage_of_mem ?_).trans (slotLoopAt_quarter a s)
      exact mem_page_of_band e₁ e₂ e₃ fun k => le_trans (by norm_num) (e₄ k)
    have hpl : ∀ s, bookPlace Q (g (slotPath a (1 / 4) (by norm_num) le_rfl s)) =
        Q.surgery (Knot.stereoInv (spacePoint Q.slots (slotLoop a s) (Real.pi / 2))) :=
      fun s => bookPlace_slotLoop Q a rfl s.2 (hcoe s)
    have hmem : ∀ s, bookPlace Q (g (slotPath a (1 / 4) (by norm_num) le_rfl s)) ∈
        P.graph.supportᶜ := fun s => hpl s ▸ (hp' s).1
    obtain ⟨q', hq'⟩ := exists_placedPath (g := bookPlace Q)
      ((slotPath a (1 / 4) (by norm_num) le_rfl).map g.continuous) hmem ⟨_, hmem 0⟩ ⟨_, hmem 1⟩
      (by simp) (by simp)
    rw [hdeg _ q' hq', ← pathClass_eq_deg_of_liesAlong φ γ hp' q' fun s =>
      (hq' s).symm.trans (hpl s), ← pathClass_of_loop φ γ hγ, hφ]

end FurtherProofs.HQFTComparison

end
