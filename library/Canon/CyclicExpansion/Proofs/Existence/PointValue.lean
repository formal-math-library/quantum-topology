import Canon.CyclicExpansion.Proofs.Existence.SmallAnnuli
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Lifts of curves beside coloured fibres

The value of a lift of a curve system beside fibres over finitely many points depends only on the
points and their polynomials. Fibres on the two sides of an annulus free of curves may be merged,
so a fibre may be moved inside its region and a colour may be repeated there.

## Main definitions

* `Canon.CurveSystem.pointsValue`: the value of the lift beside the fibres over a finite set.

## Main results

* `Canon.CurveSystem.pointsValue_merge`, `Canon.CurveSystem.pointsValue_insert_one`
* `Canon.CurveSystem.pointsValue_idempotent_eq`: only the colours of the regions matter.
* `Canon.CurveSystem.sectorValue_eq_pointsValue`
* `Canon.CurveSystem.pointsValue_sum`: the expansion in the colours.
-/

noncomputable section

open Set Filter Function Topology Polynomial Module
open scoped Manifold ContDiff Real

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The vector across an annulus, from its left to its right. -/
def AnnulusBand.acrossVector [IsManifold (𝓡 2) ∞ X] {o : ManifoldOrientation (𝓡 2) X}
    (B : AnnulusBand o) (t u : ℝ) : TangentBundle (𝓡 2) X :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) B.toFun ⟨(t, u), ((0 : ℝ), -1)⟩

theorem AnnulusBand.acrossVector_ne_zero [IsManifold (𝓡 2) ∞ X]
    {o : ManifoldOrientation (𝓡 2) X} (B : AnnulusBand o) (t u : ℝ) :
    (B.acrossVector t u).2 ≠ 0 := fun h0 =>
  one_ne_zero (neg_eq_zero.1 (congrArg Prod.snd
    ((B.positive (t, u)).bijective.1 (h0.trans (map_zero _).symm))))

/-- A non-zero constant vector. -/
def markVector : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

theorem markVector_ne_zero : markVector ≠ 0 := by
  simp [markVector]

open Classical in
/-- The points of a finite set off a given set, with a constant vector. -/
def fibreMarksOf (K : Set X) (S : Finset X) : FibreMarks K where
  num := (S.filter (· ∉ K)).card
  frame j := ⟨((S.filter (· ∉ K)).equivFin.symm j : X), markVector⟩
  injective _ _ h := (S.filter (· ∉ K)).equivFin.symm.injective (Subtype.ext h)
  notMem j := (Finset.mem_filter.1 ((S.filter (· ∉ K)).equivFin.symm j).2).2
  ne_zero _ := markVector_ne_zero

theorem range_proj_fibreMarksOf (K : Set X) (S : Finset X) :
    range (fun j => ((fibreMarksOf K S).frame j).proj) = ↑S \ K := by
  classical
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.mem_filter.1 ((S.filter (· ∉ K)).equivFin.symm j).2
  · intro hx
    exact ⟨(S.filter (· ∉ K)).equivFin ⟨x, Finset.mem_filter.2 hx⟩,
      congrArg Subtype.val ((S.filter (· ∉ K)).equivFin.symm_apply_apply _)⟩

theorem proj_fibreMarksOf_mem {K : Set X} {S : Finset X} (j : Fin (fibreMarksOf K S).num) :
    ((fibreMarksOf K S).frame j).proj ∈ S :=
  ((range_proj_fibreMarksOf K S).subset ⟨j, rfl⟩).1

theorem range_frame_fibreMarksOf (K : Set X) (S : Finset X) :
    range (fibreMarksOf K S).frame = (fun x => ⟨x, markVector⟩) '' (↑S \ K) := by
  rw [← range_proj_fibreMarksOf K S, ← range_comp]
  rfl

/-- Marks beside others. -/
def FibreMarks.append {K : Set X} (m : FibreMarks K) {n : ℕ}
    (fr : Fin n → TangentBundle (𝓡 2) X) (hinj : Injective fun j => (fr j).proj)
    (hK : ∀ j, (fr j).proj ∉ K) (h0 : ∀ j, (fr j).2 ≠ 0)
    (hd : ∀ i j, (m.frame i).proj ≠ (fr j).proj) : FibreMarks K where
  num := m.num + n
  frame := Fin.append m.frame fr
  injective i j hij := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left] at hij; rw [m.injective hij]
      | right j => simp only [Fin.append_left, Fin.append_right] at hij; exact absurd hij (hd i j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at hij
        exact absurd hij.symm (hd j i)
      | right j => simp only [Fin.append_right] at hij; rw [hinj hij]
  notMem i := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact m.notMem i
    | right i => rw [Fin.append_right]; exact hK i
  ne_zero i := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact m.ne_zero i
    | right i => rw [Fin.append_right]; exact h0 i

theorem range_finAppend {n k : ℕ} {α : Type*} (u : Fin n → α) (v : Fin k → α) :
    range (Fin.append u v) = range u ∪ range v := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, (Fin.append_left _ _ _).symm⟩
    | right i => exact .inr ⟨i, (Fin.append_right _ _ _).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨_, Fin.append_left _ _ _⟩, ⟨_, Fin.append_right _ _ _⟩]

theorem FibreMarks.range_proj_append {K : Set X} (m : FibreMarks K) {n : ℕ}
    (fr : Fin n → TangentBundle (𝓡 2) X) (hinj hK h0 hd) :
    range (fun i => ((m.append fr hinj hK h0 hd).frame i).proj) =
      range (fun i => (m.frame i).proj) ∪ range fun j => (fr j).proj := by
  change range (fun i => (Fin.append m.frame fr i).proj) = _
  rw [show (fun i => (Fin.append m.frame fr i).proj) =
      Bundle.TotalSpace.proj ∘ Fin.append m.frame fr from rfl, range_comp, range_finAppend,
    image_union, ← range_comp, ← range_comp]
  rfl

/-- The vector of a mark in the model plane. -/
def FibreMarks.vec {K : Set X} (m : FibreMarks K) (j : Fin m.num) : EuclideanSpace ℝ (Fin 2) :=
  (m.frame j).2

variable [IsManifold (𝓡 2) ∞ X] [T2Space X] {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ} {r : ℕ}

/-- A link threaded on each component by the polynomial which a function gives to its points. -/
def projValue (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)) (f : X → ℂ[X]) : ℂ :=
  Ψ (SkeinModule.threadEach (o.prod TQFT.circleOrientation) A L fun i => f (L.curve i 0).1)

variable {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}

theorem projValue_eq_of_support_eq {L L' : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (h : L.support = L'.support) {f : X → ℂ[X]}
    (hf : ∀ j t, f (L'.curve j t).1 = f (L'.curve j 0).1) :
    projValue Ψ L f = projValue Ψ L' f :=
  congrArg Ψ (SkeinModule.threadEach_eq_of_support_eq h _ _ fun i j t hij => by
    change f (L.curve i 0).1 = f (L'.curve j 0).1
    rw [hij, hf])

namespace FibreMarks

variable {K : Set X}

omit [T2Space X] in
theorem support_link_eq (m : FibreMarks K) :
    m.link.support = ⋃ v ∈ range m.frame, range (fibreBand v) := by
  rw [biUnion_range]; rfl

omit [T2Space X] in
/-- The marks with the vectors turned linearly towards others. -/
theorem isSmoothFamily_turn (m : FibreMarks K) (w : Fin m.num → EuclideanSpace ℝ (Fin 2))
    (hw : ∀ j (s : ℝ), (1 - Real.smoothTransition s) • m.vec j +
      Real.smoothTransition s • w j ≠ (0 : EuclideanSpace ℝ (Fin 2))) :
    FramedLink.IsSmoothFamily (fun j (p : ℝ × ℝ) => fibreBand
      (⟨(m.frame j).proj, (1 - Real.smoothTransition p.1) • m.vec j +
        Real.smoothTransition p.1 • w j⟩ : TangentBundle (𝓡 2) X) p.2) := by
  have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * π * t) := contMDiff_circleTurn
  refine ⟨fun j => contMDiff_equivTangentBundleProd_symm.comp (ContMDiff.prodMk ?_
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp hexp).comp
      contDiff_snd.contMDiff)), fun s => (⟨m.num, fun j => ⟨(m.frame j).proj,
        (1 - Real.smoothTransition s) • m.vec j + Real.smoothTransition s • w j⟩,
        m.injective, m.notMem, fun j => hw j s⟩ : FibreMarks K).isFramedLinkBand_fibreBand⟩
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((1 - Real.smoothTransition p.1) • m.vec j +
        Real.smoothTransition p.1 • w j : EuclideanSpace ℝ (Fin 2)) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
  intro p
  refine (Bundle.contMDiffAt_totalSpace (IB := 𝓡 2)).2 ⟨contMDiffAt_const, ?_⟩
  have hlin : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun q : ℝ × ℝ =>
      tangentCoordChange (𝓡 2) (m.frame j).proj (m.frame j).proj (m.frame j).proj
        ((1 - Real.smoothTransition q.1) • m.vec j + Real.smoothTransition q.1 • w j) :=
    ((tangentCoordChange (𝓡 2) (m.frame j).proj (m.frame j).proj
      (m.frame j).proj).contDiff.comp hc).contMDiff
  exact hlin p

end FibreMarks

/-- A vector independent of two given ones. -/
theorem exists_segments_ne_zero {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
      (∀ a : ℝ, (1 - a) • v + a • u ≠ 0) ∧ ∀ a : ℝ, (1 - a) • u + a • w ≠ 0 := by
  obtain ⟨u, huv, huw⟩ : ∃ u, u ∉ Submodule.span ℝ {v} ∧ u ∉ Submodule.span ℝ {w} := by
    have hne : ∀ z : EuclideanSpace ℝ (Fin 2), ∃ u, u ∉ Submodule.span ℝ {z} := fun z => by
      refine not_forall.1 fun h => ?_
      have h1 := finrank_span_le_card (R := ℝ) ({z} : Set (EuclideanSpace ℝ (Fin 2)))
      rw [Submodule.eq_top_iff'.2 h, finrank_top, finrank_euclideanSpace_fin] at h1
      simp at h1
    obtain ⟨a, ha⟩ := hne v
    obtain ⟨b, hb⟩ := hne w
    by_cases ha' : a ∈ Submodule.span ℝ {w}
    · by_cases hb' : b ∈ Submodule.span ℝ {v}
      · refine ⟨a + b, fun h => ha ?_, fun h => hb ?_⟩
        · simpa using sub_mem h hb'
        · simpa using sub_mem h ha'
      · exact ⟨b, hb', hb⟩
    · exact ⟨a, ha, ha'⟩
  refine ⟨u, fun h => huv (h ▸ zero_mem _), fun a h => ?_, fun a h => ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · exact hv (by simpa using h)
    · refine huv (Submodule.mem_span_singleton.2 ⟨-(1 - a) / a, ?_⟩)
      rw [add_comm, add_eq_zero_iff_eq_neg] at h
      rw [div_eq_mul_inv, mul_comm, ← smul_smul, neg_smul, ← h, smul_smul, inv_mul_cancel₀ ha,
        one_smul]
  · rcases eq_or_ne (1 - a) 0 with ha | ha
    · exact hw (by simpa [ha, (sub_eq_zero.1 ha).symm] using h)
    · refine huw (Submodule.mem_span_singleton.2 ⟨-a / (1 - a), ?_⟩)
      rw [add_eq_zero_iff_eq_neg] at h
      rw [div_eq_mul_inv, mul_comm, ← smul_smul, neg_smul, ← h, smul_smul, inv_mul_cancel₀ ha,
        one_smul]

namespace CurveSystem

variable {C : CurveSystem X} {b : Fin C.numCurves → ℤ}

open Classical in
/-- The polynomials on a lift beside fibres: `X` at the curves, given ones elsewhere. -/
def liftColour (C : CurveSystem X) (c : X → ℂ[X]) : X → ℂ[X] :=
  C.support.piecewise (fun _ => Polynomial.X) c

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] in
theorem liftColour_of_mem (c : X → ℂ[X]) {x : X} (hx : x ∈ C.support) :
    C.liftColour c x = Polynomial.X := by
  classical exact Set.piecewise_eq_of_mem _ _ _ hx

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] in
theorem liftColour_of_notMem (c : X → ℂ[X]) {x : X} (hx : x ∉ C.support) :
    C.liftColour c x = c x := by
  classical exact Set.piecewise_eq_of_notMem _ _ _ hx

omit [T2Space X] in
theorem liftColour_markedLink (m : FibreMarks C.support) (c : X → ℂ[X])
    (j : Fin (C.markedLink b m).numComponents) (t : ℝ) :
    C.liftColour c ((C.markedLink b m).curve j t).1 =
      (Fin.append (fun _ : Fin C.numCurves => Polynomial.X) fun j => c (m.frame j).proj :
        Fin (C.numCurves + m.num) → ℂ[X]) j := by
  change C.liftColour c (Fin.append (C.windLift b).band m.link.band j t).proj.1 = _
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact liftColour_of_mem c (mem_iUnion.2 ⟨i, t, rfl⟩)
  | right j =>
    rw [Fin.append_right, Fin.append_right]
    exact liftColour_of_notMem c (m.notMem j)

theorem markedValue_eq_projValue (m : FibreMarks C.support) (c : X → ℂ[X]) :
    markedValue Ψ C b m (fun j => c (m.frame j).proj) =
      projValue Ψ (C.markedLink b m) (C.liftColour c) :=
  congrArg Ψ (congrArg (SkeinModule.threadEach _ A (C.markedLink b m))
    (funext fun j => (liftColour_markedLink m c j 0).symm))

/-- A link with the framed points of a lift and its fibres has the same value. -/
theorem projValue_eq_markedValue {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (m : FibreMarks C.support) (h : L.support = (C.markedLink b m).support) (c : X → ℂ[X]) :
    projValue Ψ L (C.liftColour c) = markedValue Ψ C b m (fun j => c (m.frame j).proj) := by
  rw [markedValue_eq_projValue]
  exact projValue_eq_of_support_eq h fun j t =>
    (liftColour_markedLink m c j t).trans (liftColour_markedLink m c j 0).symm

theorem markedValue_eq_of_range_eq {m m' : FibreMarks C.support}
    (h : range m.frame = range m'.frame) (c : X → ℂ[X]) :
    markedValue Ψ C b m (fun j => c (m.frame j).proj) =
      markedValue Ψ C b m' (fun j => c (m'.frame j).proj) := by
  rw [markedValue_eq_projValue]
  refine projValue_eq_markedValue m' ?_ c
  rw [markedLink, markedLink, FramedLink.support_union, FramedLink.support_union,
    m.support_link_eq, m'.support_link_eq, h]

theorem markedValue_turn (m : FibreMarks C.support) {w : Fin m.num → EuclideanSpace ℝ (Fin 2)}
    (hw0 : ∀ j, w j ≠ 0)
    (hw : ∀ j (a : ℝ), (1 - a) • m.vec j + a • w j ≠ (0 : EuclideanSpace ℝ (Fin 2)))
    (P : Fin m.num → ℂ[X]) :
    markedValue Ψ C b m P = markedValue Ψ C b
      ⟨m.num, fun j => ⟨(m.frame j).proj, w j⟩, m.injective, m.notMem, hw0⟩ P := by
  set m' : FibreMarks C.support :=
    ⟨m.num, fun j => ⟨(m.frame j).proj, w j⟩, m.injective, m.notMem, hw0⟩
  have hfam := m.isSmoothFamily_turn w fun j s => hw j _
  have happ := (FramedLink.isSmoothFamily_const (C.windLift b)).append hfam fun s =>
    Set.disjoint_left.2 fun q hq hq' => by
      have h1 : q.1 ∈ C.support := fst_mem_support_of_mem_image (b := b) hq
      obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hq'
      exact m.notMem j h1
  let ms : ℝ → FibreMarks C.support := fun s => ⟨m.num, fun j => ⟨(m.frame j).proj,
    (1 - Real.smoothTransition s) • m.vec j + Real.smoothTransition s • w j⟩, m.injective,
    m.notMem, fun j => hw j _⟩
  have key : ∀ s, Ψ (SkeinModule.threadEach _ A (happ.member s)
      (Fin.append (fun _ : Fin C.numCurves => Polynomial.X) P)) = markedValue Ψ C b (ms s) P :=
    fun s => congrArg Ψ ((SkeinModule.threadEach_of_band_eq (K := C.markedLink b (ms s))
      (K' := happ.member s) (Equiv.refl (Fin (C.numCurves + m.num))) (fun _ => false)
      (fun (i : Fin (C.numCurves + m.num)) t => show
        (happ.member s).band i t = (C.markedLink b (ms s)).band i t from by
        simp only [FramedLink.IsSmoothFamily.member, markedLink, FramedLink.union]
        induction i using Fin.addCases with
        | left i => erw [Fin.append_left, Fin.append_left]
        | right i => erw [Fin.append_right, Fin.append_right]) _))
  have e : ∀ (m₁ : FibreMarks C.support) (fr : Fin m₁.num → TangentBundle (𝓡 2) X) hi hn hz,
      (∀ j, fr j = m₁.frame j) →
      ∀ P' : Fin m₁.num → ℂ[X],
      markedValue Ψ C b ⟨m₁.num, fr, hi, hn, hz⟩ P' = markedValue Ψ C b m₁ P' := by
    intro m₁ fr _ _ _ hf P'
    obtain rfl := funext hf
    rfl
  refine ((e m _ _ _ _ (fun j => ?_) P).symm.trans ((key 0).symm.trans
    ((congrArg Ψ (happ.threadEach_eq _ 0 1)).trans (key 1)))).trans (e m' _ _ _ _ (fun j => ?_) P)
  · exact Bundle.TotalSpace.ext rfl (heq_of_eq (show (_ : EuclideanSpace ℝ (Fin 2)) = m.vec j by
      simp))
  · exact Bundle.TotalSpace.ext rfl (heq_of_eq (show (_ : EuclideanSpace ℝ (Fin 2)) = w j by simp))

/-- The value of a lift beside fibres only depends on the set of the points. -/
theorem markedValue_eq_of_proj_range_eq {m m' : FibreMarks C.support}
    (h : range (fun j => (m.frame j).proj) = range fun j => (m'.frame j).proj) (c : X → ℂ[X]) :
    markedValue Ψ C b m (fun j => c (m.frame j).proj) =
      markedValue Ψ C b m' (fun j => c (m'.frame j).proj) := by
  choose σ hσ using fun j => h ▸ mem_range_self (f := fun j => (m.frame j).proj) j
  choose u hu0 hu1 hu2 using fun j => exists_segments_ne_zero (v := m.vec j) (m.ne_zero j)
    (w := m'.vec (σ j)) (m'.ne_zero (σ j))
  let w : Fin m.num → EuclideanSpace ℝ (Fin 2) := fun j => m'.vec (σ j)
  rw [markedValue_turn m hu0 hu1, markedValue_turn
    (⟨m.num, fun j => ⟨(m.frame j).proj, u j⟩, m.injective, m.notMem, hu0⟩ :
    FibreMarks C.support) (w := w) (fun j => m'.ne_zero (σ j)) hu2]
  refine markedValue_eq_of_range_eq (m := ⟨m.num, fun j => ⟨(m.frame j).proj, w j⟩, m.injective,
    m.notMem, fun j => m'.ne_zero (σ j)⟩) ?_ c
  have he : ∀ j, (⟨(m.frame j).proj, w j⟩ : TangentBundle (𝓡 2) X) = m'.frame (σ j) := fun j =>
    Bundle.TotalSpace.ext (hσ j).symm HEq.rfl
  refine subset_antisymm (range_subset_iff.2 fun j => ⟨σ j, (he j).symm⟩)
    (range_subset_iff.2 fun k => ?_)
  obtain ⟨j, hj⟩ := h.symm ▸ mem_range_self (f := fun k => (m'.frame k).proj) k
  exact ⟨j, (he j).trans (congrArg m'.frame (m'.injective ((hσ j).trans hj)))⟩

/-- The value of the lift beside fibres over the points of a finite set off the curves, threaded
by the given polynomials. -/
def pointsValue (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    (C : CurveSystem X) (b : Fin C.numCurves → ℤ) (S : Finset X) (c : X → ℂ[X]) : ℂ :=
  markedValue Ψ C b (fibreMarksOf C.support S)
    fun j => c ((fibreMarksOf C.support S).frame j).proj

theorem markedValue_eq_pointsValue {m : FibreMarks C.support} {S : Finset X}
    (h : range (fun j => (m.frame j).proj) = ↑S \ C.support) (c : X → ℂ[X]) :
    markedValue Ψ C b m (fun j => c (m.frame j).proj) = pointsValue Ψ C b S c :=
  markedValue_eq_of_proj_range_eq (h.trans (range_proj_fibreMarksOf _ _).symm) c

theorem pointsValue_congr {S : Finset X} {c c' : X → ℂ[X]} (h : EqOn c c' S) :
    pointsValue Ψ C b S c = pointsValue Ψ C b S c' :=
  congrArg (markedValue Ψ C b (fibreMarksOf C.support S))
    (funext fun j => h (proj_fibreMarksOf_mem j))

theorem pointsValue_dvd_congr (hΨ : SkeinModule.KillsTop r Ψ) {S : Finset X} {c c' : X → ℂ[X]}
    (h : ∀ x ∈ S, Chebyshev.S ℂ ((r : ℤ) - 1) ∣ c x - c' x) :
    pointsValue Ψ C b S c = pointsValue Ψ C b S c' := by
  refine hΨ.congr _ fun i => ?_
  induction i using Fin.addCases with
  | left i => erw [Fin.append_left, Fin.append_left]; simp
  | right j =>
    erw [Fin.append_right, Fin.append_right]
    exact h _ (proj_fibreMarksOf_mem j)

theorem pointsValue_empty (c : X → ℂ[X]) :
    pointsValue Ψ C b ∅ c = Ψ (SkeinModule.mk _ ℂ A (C.windLift b)) := by
  rw [pointsValue, markedValue_eq_projValue, projValue_eq_of_support_eq (Ψ := Ψ)
    (L' := C.windLift b) (f := C.liftColour c) (L := C.markedLink b _) ?_ fun i t => ?_,
    projValue, ← SkeinModule.threadEach_X]
  · exact congrArg Ψ (congrArg _ (funext fun i =>
      liftColour_of_mem c (mem_iUnion.2 ⟨i, 0, rfl⟩)))
  · rw [markedLink, FramedLink.support_union]
    refine union_eq_self_of_subset_right ?_
    rintro _ ⟨_, ⟨j, rfl⟩, -⟩
    exact absurd (proj_fibreMarksOf_mem (K := C.support) (S := (∅ : Finset X)) j)
      (Finset.notMem_empty _)
  · exact (liftColour_of_mem c (mem_iUnion.2 ⟨i, t, rfl⟩)).trans
      (liftColour_of_mem c (mem_iUnion.2 ⟨i, 0, rfl⟩)).symm

theorem append_update_natAdd {n k : ℕ} (u : Fin n → ℂ[X]) (v : Fin k → ℂ[X]) (j : Fin k)
    (p : ℂ[X]) :
    Fin.append u (update v j p) = update (Fin.append u v) (Fin.natAdd n j) p := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, update_of_ne (fun h => by
      have := congrArg Fin.val h; simp at this; omega), Fin.append_left]
  | right i => simp [update_apply, Fin.append_right, Fin.natAdd_inj]

/-- The value is a multilinear function of the polynomials on the fibres. -/
def markedMap (Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ)
    (C : CurveSystem X) (b : Fin C.numCurves → ℤ) (m : FibreMarks C.support) :
    MultilinearMap ℂ (fun _ : Fin m.num => ℂ[X]) ℂ :=
  MultilinearMap.mk' (fun P => markedValue Ψ C b m P)
    (fun P j p q => by
      simp only [markedValue, append_update_natAdd]
      rw [← map_add]
      exact congrArg Ψ (SkeinModule.threadEach_update_add _ _ _ p q))
    (fun P j a p => by
      simp only [markedValue, append_update_natAdd]
      rw [← map_smul]
      exact congrArg Ψ ((SkeinModule.threadAt (C.markedLink b m) _ (Fin.natAdd _ j)).map_smul a p))

open Classical in
/-- The polynomials on the fibres enter linearly. -/
theorem pointsValue_sum {ι : Type*} (T : X → Finset ι) (g : X → ι → ℂ[X]) (S : Finset X)
    (hS : ↑S ⊆ C.supportᶜ) :
    pointsValue Ψ C b S (fun x => ∑ s ∈ T x, g x s) =
      ∑ κ ∈ S.pi T, pointsValue Ψ C b S
        (fun x => if h : x ∈ S then g x (κ x h) else 0) := by
  set m := fibreMarksOf C.support S
  have hF : ∀ c : X → ℂ[X],
      pointsValue Ψ C b S c = markedMap Ψ C b m fun j => c (m.frame j).proj := fun _ => rfl
  rw [hF, MultilinearMap.map_sum_finset]
  have hmem : ∀ j, (m.frame j).proj ∈ S := fun j =>
    (proj_fibreMarksOf_mem j)
  have hinv : ∀ x (hx : x ∈ S), ∃ j, (m.frame j).proj = x := fun x hx =>
    (range_proj_fibreMarksOf C.support S).symm.subset
      (⟨hx, hS hx⟩ : x ∈ ↑S \ C.support)
  choose ι' hι' using hinv
  refine Finset.sum_bij' (fun v _ x hx => v (ι' x hx))
    (fun κ _ j => κ (m.frame j).proj (hmem j)) (fun v hv => ?_) (fun κ hκ => ?_) (fun v _ => ?_)
    (fun κ _ => ?_) fun v _ => ?_
  · exact Finset.mem_pi.2 fun x hx => by
      have := Fintype.mem_piFinset.1 hv (ι' x hx)
      rwa [hι'] at this
  · exact Fintype.mem_piFinset.2 fun j => Finset.mem_pi.1 hκ _ _
  · exact funext fun j => congrArg v (m.injective (hι' _ _))
  · funext x hx
    change κ _ _ = κ x hx
    congr 1
    exact hι' x hx
  · rw [hF]
    refine congrArg (markedMap Ψ C b m) (funext fun j => ?_)
    rw [dif_pos (hmem j)]
    exact congrArg (g _) (congrArg v (m.injective (hι' _ _)).symm)

/-- Fibres across an annulus off the curves and the other fibres, read in its thickened torus. -/
theorem boxValue_meridianStack_eq [DecidableEq X] (B : AnnulusBand o) {S : Finset X}
    (hB : Disjoint B.core (C.support ∪ ↑S)) {n : ℕ} {h : Fin n → openUnitInterval}
    (hh : StrictAnti h) (c : X → ℂ[X]) :
    ∃ (hK : Disjoint (C.markedLink b (fibreMarksOf C.support S)).image (B.core ×ˢ univ)),
      B.boxValue Ψ (C.markedLink b (fibreMarksOf C.support S)) hK
        (fun i => C.liftColour c ((C.markedLink b (fibreMarksOf C.support S)).curve i 0).1)
        (meridianStack hh) (fun j => c (B.toFun (0, 1 / 2 - h j))) =
      pointsValue Ψ C b (S ∪ Finset.univ.image fun j => B.toFun (0, 1 / 2 - h j)) c := by
  set m := fibreMarksOf C.support S
  have hK : Disjoint (C.markedLink b m).image (B.core ×ˢ univ) := by
    rw [markedLink, FramedLink.image_union]
    refine Set.disjoint_left.2 fun q hq hq' => ?_
    rcases hq with hq | hq
    · exact hB.notMem_of_mem_left hq'.1 (.inl (fst_mem_support_of_mem_image hq))
    · obtain ⟨j, hj⟩ := m.fst_mem_of_mem_image hq
      exact hB.notMem_of_mem_left hq'.1
        (.inr (hj ▸ (proj_fibreMarksOf_mem j)))
  refine ⟨hK, ?_⟩
  set p : Fin n → X := fun j => B.toFun (0, 1 / 2 - h j)
  have hcore : ∀ j, p j ∈ B.core := fun j =>
    B.apply_mem_core 0 ⟨by linarith [(h j).2.2], by linarith [(h j).2.1]⟩
  let fr : Fin n → TangentBundle (𝓡 2) X := fun j =>
    B.acrossVector 0 (1 / 2 - h j)
  let m' : FibreMarks C.support := m.append fr
    (fun i j hij => hh.injective (Subtype.ext (sub_right_injective (B.injective _ _ hij).1)))
    (fun j h => hB.notMem_of_mem_left (hcore j) (.inl h)) (fun j => B.acrossVector_ne_zero _ _)
    fun i j hij => hB.notMem_of_mem_left (hcore j)
      (.inr (show p j ∈ S from (show (m.frame i).proj = p j from hij) ▸ proj_fibreMarksOf_mem i))
  have hpts : range (fun j => (m'.frame j).proj) =
      ↑(S ∪ Finset.univ.image p) \ C.support := by
    refine (m.range_proj_append fr _ _ _ _).trans ?_
    rw [range_proj_fibreMarksOf, Finset.coe_union, Finset.coe_image,
      Finset.coe_univ, image_univ, union_sdiff_distrib]
    exact congrArg _ (sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨j, rfl⟩ := hx
      exact hB.notMem_of_mem_left (hcore j) (.inl hx'))).symm
  rw [← markedValue_eq_pointsValue hpts c]
  set L := (meridianStack hh).map B.contMDiff_box B.box_injective
    B.isOrientationPreserving_box.injective_mfderiv
  have hband : ∀ j t, L.band j t = FibreMarks.fibreBand (fr j) t := fun j t => by
    change tangentMap _ _ B.box ((Skein.Torus.curve 1 0 1 isCoprime_one_right).verticalBand
      (h j) 1 t) = _
    have hline : (Skein.Torus.curve 1 0 1 isCoprime_one_right) t =
        Skein.Torus.angleMap 1 (0, 2 * π * t) := by
      simp [Skein.Torus.curve, Skein.Torus.line, Skein.Torus.angleMap]
    rw [SimpleClosedCurve.verticalBand, hline, B.tangentMap_box_vertical, zero_div]
    rfl
  have hcol : ∀ j t, C.liftColour c (L.curve j t).1 = c (p j) := fun j t => by
    change C.liftColour c (L.band j t).proj.1 = _
    rw [hband]
    exact liftColour_of_notMem c fun h => hB.notMem_of_mem_left (hcore j) (.inl h)
  refine Eq.trans ?_ (projValue_eq_markedValue (L := L.union (C.markedLink b m)
    ((meridianStack hh).disjoint_image_map _ _ _ (hK.mono_right B.range_box_subset))) m' ?_ c)
  · refine congrArg Ψ (congrArg (SkeinModule.threadEach _ A _) (funext fun i => ?_))
    induction i using Fin.addCases with
    | left j =>
      erw [Fin.append_left]
      refine Eq.trans (hcol j 0).symm ?_
      change C.liftColour c (L.band j 0).proj.1 =
        C.liftColour c (Fin.append L.band (C.markedLink b m).band (Fin.castAdd _ j) 0).proj.1
      erw [Fin.append_left]
    | right j =>
      erw [Fin.append_right]
      change C.liftColour c ((C.markedLink b m).band j 0).proj.1 =
        C.liftColour c (Fin.append L.band (C.markedLink b m).band (Fin.natAdd _ j) 0).proj.1
      erw [Fin.append_right]
  · have hL : L.support = ⋃ v ∈ range fr, range (FibreMarks.fibreBand v) := by
      rw [biUnion_range]
      exact iUnion_congr fun j => congrArg range (funext (hband j))
    have hr : range m'.frame = range m.frame ∪ range fr := range_finAppend _ _
    rw [FramedLink.support_union, show (C.markedLink b m).support = _ from
        FramedLink.support_union _ _ _, show (C.markedLink b m').support = _ from
        FramedLink.support_union _ _ _, hL, m.support_link_eq, m'.support_link_eq, hr,
        biUnion_union,
      union_comm, union_assoc]

/-- The heights of two fibres, the first on the right of the annulus. -/
def pairHeights : Fin 2 → openUnitInterval :=
  ![⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩]

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] in
theorem strictAnti_pairHeights : StrictAnti pairHeights :=
  Fin.strictAnti_iff_succ_lt.2 fun i => by
    change ((pairHeights i.succ : ℝ) < pairHeights i.castSucc)
    fin_cases i
    simp [pairHeights]
    norm_num

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] in
/-- A function locally constant off the curves is constant on each region. -/
theorem eq_of_mem_connectedComponentIn {σ : X → ℤ} (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x)
    {x y : X}
    (hy : y ∈ connectedComponentIn C.supportᶜ x) : σ y = σ x := by
  have hx : x ∈ C.supportᶜ := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hy
    exact hy
  exact isPreconnected_connectedComponentIn.constant (f := σ) (fun w hw =>
    (continuousAt_const.congr ((hσ w (connectedComponentIn_subset _ _ hw)).mono
      fun _ h => h.symm)).continuousWithinAt) hy (mem_connectedComponentIn hx)

section Merge

variable [DecidableEq X]

/-- Fibres over two points facing each other across an annulus off the rest merge into one. -/
theorem pointsValue_merge (B : AnnulusBand o) {S : Finset X}
    (hB : Disjoint B.core (C.support ∪ ↑S)) {c c' : X → ℂ[X]} (hc : EqOn c c' S)
    (hp : c' (B.toFun (0, -(1 / 4))) = c (B.toFun (0, -(1 / 4))) * c (B.toFun (0, 1 / 4))) :
    pointsValue Ψ C b (insert (B.toFun (0, -(1 / 4))) (insert (B.toFun (0, 1 / 4)) S)) c =
      pointsValue Ψ C b (insert (B.toFun (0, -(1 / 4))) S) c' := by
  set p := B.toFun (0, -(1 / 4))
  set q := B.toFun (0, 1 / 4)
  obtain ⟨hK, h2⟩ := boxValue_meridianStack_eq (Ψ := Ψ) (b := b) B hB strictAnti_pairHeights c
  have hh1 : StrictAnti (![⟨3 / 4, by norm_num, by norm_num⟩] : Fin 1 → openUnitInterval) :=
    fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  obtain ⟨_, h1⟩ := boxValue_meridianStack_eq (Ψ := Ψ) (b := b) B hB hh1 c'
  have hR : (fun i => C.liftColour c ((C.markedLink b (fibreMarksOf C.support S)).curve i 0).1) =
      fun i => C.liftColour c' ((C.markedLink b (fibreMarksOf C.support S)).curve i 0).1 := by
    funext i
    rw [liftColour_markedLink, liftColour_markedLink,
      show (fun j => c ((fibreMarksOf C.support S).frame j).proj) =
        fun j => c' ((fibreMarksOf C.support S).frame j).proj from
      funext fun j => hc (proj_fibreMarksOf_mem j)]
  rw [hR] at h2
  have e : (2⁻¹ - 3 / 4 : ℝ) = -4⁻¹ := by norm_num
  have e' : (2⁻¹ - 4⁻¹ : ℝ) = 4⁻¹ := by norm_num
  have hs2 : S ∪ Finset.univ.image (fun j => B.toFun (0, 1 / 2 - pairHeights j)) =
      insert p (insert q S) := by
    ext x
    simp [pairHeights, Fin.exists_fin_two, e, e', p, q, eq_comm]
    tauto
  have hs1 : S ∪ Finset.univ.image (fun j : Fin 1 => B.toFun (0, 1 / 2 -
      ((![⟨3 / 4, by norm_num, by norm_num⟩] : Fin 1 → openUnitInterval) j : ℝ))) =
      insert p S := by
    ext x
    simp [e, p]
  rw [hs2] at h2
  rw [hs1] at h1
  rw [← h2, ← h1]
  refine boxValue_meridianStack_congr B hK _ strictAnti_pairHeights hh1 ?_
  simp [pairHeights, Fin.prod_univ_two, e, e', p, q] at hp ⊢
  exact hp.symm

/-- A fibre threaded by one may be left out. -/
theorem pointsValue_insert_one (o : ManifoldOrientation (𝓡 2) X)
    {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ} {S : Finset X} {p : X}
    (hpC : p ∉ C.support) (hpS : p ∉ S) {c : X → ℂ[X]} (hc : c p = 1) :
    pointsValue Ψ C b (insert p S) c = pointsValue Ψ C b S c := by
  have hU : (C.support ∪ ↑S)ᶜ ∈ 𝓝 p :=
    (C.isCompact_support.isClosed.union S.finite_toSet.isClosed).isOpen_compl.mem_nhds
      (fun h => h.elim hpC hpS)
  obtain ⟨V, hV, -, hband⟩ := AnnulusBand.exists_smallBand o hU
  have := neBot_nhdsWithin_compl_singleton p
  obtain ⟨q, hqV, hqp⟩ := (Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hV)
    (self_mem_nhdsWithin : _ ∈ 𝓝[≠] p)))
  obtain ⟨B, hBU, hBp, -⟩ := hband q hqV hqp
  have hB : Disjoint B.core (C.support ∪ ↑S) := Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨v, -, rfl⟩ := hx
    exact hBU ⟨v, rfl⟩ hx'
  have hh1 : StrictAnti (![⟨3 / 4, by norm_num, by norm_num⟩] : Fin 1 → openUnitInterval) :=
    fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hh0 : StrictAnti (![] : Fin 0 → openUnitInterval) := fun i => i.elim0
  obtain ⟨hK, h1⟩ := boxValue_meridianStack_eq (Ψ := Ψ) (b := b) B hB hh1 c
  obtain ⟨_, h0⟩ := boxValue_meridianStack_eq (Ψ := Ψ) (b := b) B hB hh0 c
  have e : (2⁻¹ - 3 / 4 : ℝ) = -4⁻¹ := by norm_num
  have hs1 : S ∪ Finset.univ.image (fun j : Fin 1 => B.toFun (0, 1 / 2 -
      ((![⟨3 / 4, by norm_num, by norm_num⟩] : Fin 1 → openUnitInterval) j : ℝ))) =
      insert p S := by
    ext x
    simp [e, ← hBp]
  rw [hs1] at h1
  simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.union_empty] at h0
  rw [← h1, ← h0]
  refine boxValue_meridianStack_congr B hK _ hh1 hh0 ?_
  simp [e, ← hBp] at hc ⊢
  exact hc

/-- A fibre moves to the nearby points. -/
theorem eventually_pointsValue_move (o : ManifoldOrientation (𝓡 2) X)
    {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ} {S : Finset X} {p : X}
    (hpC : p ∉ C.support) (hpS : p ∉ S) (c : X → ℂ[X]) (P : ℂ[X]) :
    ∀ᶠ q in 𝓝 p, (q ∉ C.support ∧ q ∉ S) ∧
      pointsValue Ψ C b (insert q S) (update c q P) =
        pointsValue Ψ C b (insert p S) (update c p P) := by
  have hU : (C.support ∪ ↑S)ᶜ ∈ 𝓝 p :=
    (C.isCompact_support.isClosed.union S.finite_toSet.isClosed).isOpen_compl.mem_nhds
      (fun h => h.elim hpC hpS)
  obtain ⟨V, hV, hVU, hband⟩ := AnnulusBand.exists_smallBand o hU
  filter_upwards [hV] with q hq
  have hq' := hVU hq
  simp only [mem_compl_iff, mem_union, Finset.mem_coe, not_or] at hq'
  refine ⟨hq', ?_⟩
  rcases eq_or_ne q p with rfl | hne
  · rfl
  obtain ⟨B, hBU, hBp, hBq⟩ := hband q hq hne
  have hB : Disjoint B.core (C.support ∪ ↑S) := Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨v, -, rfl⟩ := hx
    exact hBU ⟨v, rfl⟩ hx'
  have hS : ∀ (x : X) (a : ℂ[X]), x ∉ S → EqOn (update c x a) c S := fun x a hx y hy =>
    update_of_ne (by rintro rfl; exact hx hy) _ _
  set c₂ := update (update c q P) p 1 with hc₂
  have hc₂S : EqOn c₂ c S := fun y hy =>
    (update_of_ne (by rintro rfl; exact hpS hy) _ _).trans (hS q P hq'.2 hy)
  have h1 := pointsValue_merge (Ψ := Ψ) (b := b) B hB (c := c₂) (c' := update c p P)
    (fun y hy => (hc₂S hy).trans (hS p P hpS hy).symm)
    (by rw [hBp, hBq, update_self, hc₂, update_self, update_of_ne hne, update_self, one_mul])
  rw [hBp, hBq] at h1
  rw [← h1, pointsValue_insert_one o hpC (by simp [hne.symm, hpS]) (by rw [hc₂, update_self])]
  exact pointsValue_congr fun y hy => by
    rw [hc₂]
    refine (update_of_ne ?_ _ _).symm
    rintro rfl
    rcases Finset.mem_insert.1 hy with h | h
    exacts [hne h.symm, hpS h]

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] [DecidableEq X] in
theorem isPreconnected_diff_finset [T1Space X] {U : Set X} (hU : IsOpen U) (hc : IsPreconnected U)
    (S : Finset X) : IsPreconnected (U \ ↑S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hc
  | insert x S _ ih =>
    rw [Finset.coe_insert, ← union_singleton, ← sdiff_sdiff]
    exact Canon.isPreconnected_diff_singleton (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      (hU.sdiff S.finite_toSet.isClosed) ih x

/-- A fibre moves anywhere in its region off the other fibres. -/
theorem pointsValue_move (o : ManifoldOrientation (𝓡 2) X)
    {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ} {S : Finset X} {p q : X}
    (hpC : p ∉ C.support) (hpS : p ∉ S) (hqS : q ∉ S)
    (hq : q ∈ connectedComponentIn C.supportᶜ p) (c : X → ℂ[X]) (P : ℂ[X]) :
    pointsValue Ψ C b (insert q S) (update c q P) =
      pointsValue Ψ C b (insert p S) (update c p P) := by
  set f : X → ℂ := fun x => pointsValue Ψ C b (insert x S) (update c x P)
  set W := (C.support ∪ ↑S)ᶜ with hW
  have hloc : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, y ∈ W ∧ f y = f x := fun x hx => by
    simp only [hW, mem_compl_iff, mem_union, Finset.mem_coe, not_or] at hx
    filter_upwards [eventually_pointsValue_move o hx.1 hx.2 c P] with y hy
    exact ⟨fun h => h.elim hy.1.1 hy.1.2, hy.2⟩
  set u := {x ∈ W | f x = f p}
  set v := {x ∈ W | f x ≠ f p}
  have hu : IsOpen u := isOpen_iff_eventually.2 fun x hx =>
    (hloc x hx.1).mono fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
  have hv : IsOpen v := isOpen_iff_eventually.2 fun x hx =>
    (hloc x hx.1).mono fun y hy => ⟨hy.1, fun h => hx.2 (hy.2.symm.trans h)⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hpc : p ∈ connectedComponentIn C.supportᶜ p := mem_connectedComponentIn hpC
  have hconn := isPreconnected_diff_finset (C.isOpen_compl_support.connectedComponentIn (x := p))
    isPreconnected_connectedComponentIn S
  have hsub : connectedComponentIn C.supportᶜ p \ ↑S ⊆ u ∪ v := fun x hx => by
    have hxW : x ∈ W := fun h => h.elim (connectedComponentIn_subset _ _ hx.1) hx.2
    by_cases h : f x = f p
    exacts [.inl ⟨hxW, h⟩, .inr ⟨hxW, h⟩]
  exact (hconn.subset_left_of_subset_union hu hv
    (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2) hsub
    ⟨p, ⟨hpc, hpS⟩, fun h => h.elim hpC hpS, rfl⟩ ⟨hq, hqS⟩).2

/-- Finitely many points of a set meeting every region do not change the value of a colouring. -/
theorem pointsValue_idempotent_insert (o : ManifoldOrientation (𝓡 2) X)
    {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 1 ≤ r) (hΨ : SkeinModule.KillsTop r Ψ)
    {σ : X → ℤ} (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x) {S : Finset X} {p : X}
    (hpC : p ∉ C.support) (hpS : p ∉ S) {j : X} (hj : j ∈ S)
    (hjp : j ∈ connectedComponentIn C.supportᶜ p) :
    pointsValue Ψ C b (insert p S) (fun x => colourIdempotent A r (σ x)) =
      pointsValue Ψ C b S (fun x => colourIdempotent A r (σ x)) := by
  set c : X → ℂ[X] := fun x => colourIdempotent A r (σ x)
  have hjC : j ∉ C.support := connectedComponentIn_subset _ _ hjp
  have hU : (C.support ∪ ↑(S.erase j))ᶜ ∩ {y | σ y = σ j} ∩ connectedComponentIn C.supportᶜ p
      ∈ 𝓝 j := by
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
    refine inter_mem (inter_mem ((C.isCompact_support.isClosed.union
      (S.erase j).finite_toSet.isClosed).isOpen_compl.mem_nhds
        (fun h => h.elim hjC (by simp))) (hσ j hjC))
      (C.isOpen_compl_support.connectedComponentIn.mem_nhds hjp)
  obtain ⟨V, hV, hVU, hband⟩ := AnnulusBand.exists_smallBand o hU
  have := neBot_nhdsWithin_compl_singleton j
  obtain ⟨q, hqV, hqj⟩ := (Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hV)
    (self_mem_nhdsWithin : _ ∈ 𝓝[≠] j)))
  obtain ⟨B, hBU, hBj, hBq⟩ := hband q hqV hqj
  have hB : Disjoint B.core (C.support ∪ ↑(S.erase j)) := Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨v, -, rfl⟩ := hx
    exact (hBU ⟨v, rfl⟩).1.1 hx'
  have hσq : σ q = σ j := (hVU hqV).1.2
  have hdvd : Chebyshev.S ℂ ((r : ℤ) - 1) ∣ c j * c q - c j :=
    chebyshevS_dvd_of_eval_colourEigen hA hr fun t ht => by
      simp only [c, hσq, eval_sub, eval_mul, eval_colourIdempotent hA _ ht]
      split_ifs <;> simp
  have h1 := pointsValue_merge (Ψ := Ψ) (b := b) B hB (c := c) (c' := update c j (c j * c q))
    (fun y hy => (update_of_ne (Finset.ne_of_mem_erase hy) _ _).symm)
    (by rw [hBj, hBq, update_self])
  rw [hBj, hBq, Finset.insert_comm, Finset.insert_erase hj] at h1
  have h2 : pointsValue Ψ C b S (update c j (c j * c q)) = pointsValue Ψ C b S c :=
    pointsValue_dvd_congr hΨ fun y _ => by
      rcases eq_or_ne y j with rfl | hy
      · rwa [update_self]
      · rw [update_of_ne hy, sub_self]; exact dvd_zero _
  have hqS : q ∉ S := fun h => by
    rcases eq_or_ne q j with h' | h'
    · exact hqj h'
    · exact (hVU hqV).1.1 (.inr (Finset.mem_erase.2 ⟨h', h⟩))
  have h3 := pointsValue_move o (Ψ := Ψ) (b := b) hpC hpS hqS (hVU hqV).2 c (c q)
  rw [update_eq_self, h1, h2] at h3
  rw [h3]
  refine pointsValue_congr fun y _ => ?_
  rcases eq_or_ne y p with rfl | hy
  · rw [update_self]
    refine congrArg (colourIdempotent A r) (Eq.symm ?_)
    exact eq_of_mem_connectedComponentIn hσ (hVU hqV).2
  · rw [update_of_ne hy]

/-- The value of a colouring through any points meeting every region. -/
theorem pointsValue_idempotent_eq (o : ManifoldOrientation (𝓡 2) X)
    {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 1 ≤ r) (hΨ : SkeinModule.KillsTop r Ψ)
    {σ : X → ℤ} (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x) {S T : Finset X}
    (hS : ↑S ⊆ C.supportᶜ) (hT : ↑T ⊆ C.supportᶜ)
    (hSm : ∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x)
    (hTm : ∀ x ∉ C.support, ∃ j ∈ T, j ∈ connectedComponentIn C.supportᶜ x) :
    pointsValue Ψ C b S (fun x => colourIdempotent A r (σ x)) =
      pointsValue Ψ C b T (fun x => colourIdempotent A r (σ x)) := by
  have key : ∀ (S T : Finset X), ↑S ⊆ C.supportᶜ → ↑T ⊆ C.supportᶜ →
      (∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x) →
      pointsValue Ψ C b (S ∪ T) (fun x => colourIdempotent A r (σ x)) =
        pointsValue Ψ C b S (fun x => colourIdempotent A r (σ x)) := by
    intro S T hS hT hSm
    induction T using Finset.induction_on with
    | empty => rw [Finset.union_empty]
    | insert p T _ ih =>
      rw [Finset.coe_insert, insert_subset_iff] at hT
      by_cases hp : p ∈ S ∪ T
      · rw [Finset.union_insert, Finset.insert_eq_of_mem hp, ih hT.2]
      · obtain ⟨j, hj, hjp⟩ := hSm p hT.1
        rw [Finset.union_insert, pointsValue_idempotent_insert o hA hr hΨ hσ hT.1 hp
          (Finset.mem_union_left _ hj) hjp, ih hT.2]
  rw [← key S T hS hT hSm, Finset.union_comm, key T S hT hS hTm]

/-- The value of a colouring in range through any points meeting every region. -/
theorem sectorValue_eq_pointsValue (o : ManifoldOrientation (𝓡 2) X)
    {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 1 ≤ r) (hΨ : SkeinModule.KillsTop r Ψ)
    {σ : X → ℤ} (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x)
    (hσr : ∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)) {S : Finset X} (hS : ↑S ⊆ C.supportᶜ)
    (hSm : ∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x) :
    sectorValue r Ψ C σ = pointsValue Ψ C 0 S (fun x => colourIdempotent A r (σ x)) := by
  have hex : ∃ m : FibreMarks C.support, m.Meets := ⟨fibreMarksOf C.support S, fun x hx => by
    obtain ⟨j, hj, hjx⟩ := hSm x hx
    obtain ⟨i, hi⟩ := (range_proj_fibreMarksOf C.support S).symm.subset ⟨hj, hS hj⟩
    exact ⟨i, by rw [show ((fibreMarksOf C.support S).frame i).proj = j from hi]; exact hjx⟩⟩
  rw [sectorValue, dif_pos (⟨hσr, hex⟩ : _ ∧ _)]
  set m := hex.choose
  rw [markedValue_eq_pointsValue (S := Finset.univ.image fun j => (m.frame j).proj) (by
    rw [Finset.coe_image, Finset.coe_univ, image_univ, eq_comm, sdiff_eq_left,
      Set.disjoint_left]
    rintro _ ⟨j, rfl⟩
    exact m.notMem j) fun x => colourIdempotent A r (σ x)]
  refine pointsValue_idempotent_eq o hA hr hΨ hσ ?_ hS (fun x hx => ?_) hSm
  · rw [Finset.coe_image, Finset.coe_univ, image_univ]
    rintro _ ⟨j, rfl⟩
    exact m.notMem j
  · obtain ⟨j, hj⟩ := hex.choose_spec x hx
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩

end Merge

end CurveSystem

end Canon

end
