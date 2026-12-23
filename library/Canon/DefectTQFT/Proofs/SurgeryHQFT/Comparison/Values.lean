/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.Assembly
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowKernels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SurgeryPageValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemTheory

/-!
# The values of a state sum theory at presentations

On a closed connected manifold a state sum theory takes the state sum of the system of the book of
any presentation, in the gauge that labels the first row by the presentation.  The labels of the
halves of a slit have then the degrees `1` and the inverse of that of the component.  So when, for
fixed labels on the halves of the slits, the sum over the rim of the traces of the operators of
the row is the coloured trace of the braid at the induced objects, the value is that of the
presentation for the centre.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.rimRowSum`: the sum over the rim of the traces.
* `DefectTQFT.SurgeryHQFT.slitLabels`: the labels on the halves of the slits.
* `DefectTQFT.SurgeryHQFT.RowsAbsorbed`: the hypothesis on the operators of the row.

## Main results

* `DefectTQFT.SurgeryHQFT.systemSum_map`: the sum of a system carried by a homeomorphism that
  fixes the boundaries of its tetrahedra.
* `DefectTQFT.SurgeryHQFT.systemSum_of_embedding`: the sum with labels and states from smaller
  sets.
* `DefectTQFT.SurgeryHQFT.stateSumValue_eq_xSurgeryValue_of_rows`: the value.
* `DefectTQFT.SurgeryHQFT.stateSumHQFT_iso_surgeryHQFT_of_rows`: the comparison.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction HQFT HQFT.StateSum Set Function
open CategoryTheory.PivotalCategoryB (scalarDim)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem
open StateSum (assignSum)
open ReshetikhinTuraev (Component)

section Map

variable {W : Type} [TopologicalSpace W] {B B' : Set W} {G : Type w'} [Group G]
  {k : Type*} [Field k] {J I₀ : Type*}

open scoped Classical in
/-- **A homeomorphism fixing the boundaries of the tetrahedra keeps the state sum.** -/
theorem systemSum_map [Nonempty J] [Nonempty I₀] (ρ : PathDegree W G) {T : TetraSystem W B}
    (hT : T.IsGlued) (e : W ≃ₜ W) (he : e '' B = B')
    (hfix : ∀ t y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) → e (T.cell t y) = T.cell t y)
    (gp gn : StateSum.TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀)
    (d : J → k) (c : k) :
    systemSum ρ (T.map e he) gp gn col st d c = systemSum ρ T gp gn col st d c := by
  have hz : ∀ (a b : Fin 4) (q : stdSimplex ℝ (Fin 2)),
      ∃ j, (stdSimplex.map ![a, b] q : stdSimplex ℝ (Fin 4)) j = 0 := fun a b q => by
    obtain ⟨j, hj⟩ : ∃ j, ∀ i, ![a, b] i ≠ j := by revert a b; decide
    refine ⟨j, ?_⟩
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.filter_false_of_mem fun i _ => hj i, Finset.sum_empty]
  have hc : ∀ t a b, (T.map e he).edgeCentre t a b = T.edgeCentre t a b := fun t a b =>
    hfix t _ (hz a b _)
  have hface : ∀ t j, (T.map e he).faceCentre t j = T.faceCentre t j := fun t j =>
    hfix t _ ⟨j, (faceMiddle_eq_zero_iff j j).2 rfl⟩
  have hv : ∀ t i, (T.map e he).cell t (stdSimplex.vertex i) = T.cell t (stdSimplex.vertex i) :=
    fun t i => by
      obtain ⟨j, hj⟩ : ∃ j, j ≠ i := ⟨i + 1, by revert i; decide⟩
      exact hfix t _ ⟨j, by simp [hj]⟩
  have hd : ∀ t a b, ρ.deg ((T.map e he).edge t a b) = ρ.deg (T.edge t a b) := fun t a b =>
    ρ.deg_eq_of_apply_eq _ _ fun s => hfix t _ (hz a b _)
  have hedges : (T.map e he).edgeCentres = T.edgeCentres := by
    ext p
    simp only [mem_edgeCentres]
    exact exists_congr fun t => exists_congr fun a => exists_congr fun b =>
      and_congr_right fun _ => by rw [hc]
  have hfaces : (T.map e he).faceCentres = T.faceCentres := by
    ext p
    simp only [mem_faceCentres]
    exact exists_congr fun t => exists_congr fun j => by rw [hface]
  have hverts : (T.map e he).vertexPoints = T.vertexPoints := by
    ext p
    simp only [mem_vertexPoints]
    exact exists_congr fun t => exists_congr fun i => by rw [hv]
  have hcol : colourDeg ρ (T.map e he) = colourDeg ρ T := by
    funext p
    by_cases hp : p ∈ T.edgeCentres
    · obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hp
      rw [colourDeg_edgeCentre ρ T hT hab]
      refine (congrArg _ (hc t a b).symm).trans ?_
      exact (colourDeg_edgeCentre ρ _ (hT.map e he) hab).trans (hd t b a)
    · rw [colourDeg, colourDeg, PathDegree.centreValue, PathDegree.centreValue, dif_neg, dif_neg]
      · rintro ⟨t, a, b, hab, e'⟩
        exact hp (T.mem_edgeCentres.2 ⟨t, a, b, hab, e'⟩)
      · rintro ⟨t, a, b, hab, e'⟩
        exact hp (T.mem_edgeCentres.2 ⟨t, a, b, hab, (hc t a b).symm.trans e'⟩)
  have hst : ∀ χ, stateSet (T.map e he) st χ = stateSet T st χ := fun χ => by
    funext p
    by_cases hp : ∃ t j, T.faceCentre t j = p
    · obtain ⟨t, j, rfl⟩ := hp
      rw [stateSet_faceCentre T st χ t j, ← hface t j]
      refine (stateSet_faceCentre (T.map e he) st χ t j).trans ?_
      exact congr (congrArg₂ st (congrArg χ (hc t _ _)) (congrArg χ (hc t _ _)))
        (congrArg χ (hc t _ _))
    · rw [stateSet, stateSet, dif_neg hp, dif_neg]
      exact fun ⟨t, j, h⟩ => hp ⟨t, j, (hface t j).symm.trans h⟩
  simp only [systemSum, hverts, hedges, hfaces, hcol, hst]
  refine congrArg (_ * ·) (congrArg (assignSum _ _ _) (funext fun χ => congrArg (_ * ·)
    (congrArg (assignSum _ _ _) (funext fun s => Finset.prod_congr rfl fun t _ => ?_))))
  unfold cellWeight
  simp only [hc, hface]
  rfl

variable {J' I₀' : Type*}

omit [TopologicalSpace W] in
open scoped Classical in
/-- Assignments of values that come from a smaller set. -/
theorem assignSum_of_embedding {α β M : Type*} [AddCommMonoid M] (ι : β ↪ α) {E : Finset W}
    {col : W → Finset α} {col' : W → Finset β} (hcol : ∀ x ∈ E, col x = (col' x).map ι)
    (b : W → α) (b' : W → β) {F : (W → α) → M} {F' : (W → β) → M}
    (hF : ∀ χ χ', (∀ x ∈ E, χ x = ι (χ' x)) → F χ = F' χ') :
    assignSum col E b F = assignSum col' E b' F' := by
  unfold assignSum
  refine (Finset.sum_bij (fun f _ x hx => ι (f x hx)) (fun f hf => ?_) (fun f _ f' _ h => ?_)
    (fun f hf => ?_) fun f _ => ?_).symm
  · exact Finset.mem_pi.2 fun x hx =>
      hcol x hx ▸ Finset.mem_map_of_mem ι (Finset.mem_pi.1 hf x hx)
  · exact funext₂ fun x hx => ι.injective (congrFun₂ h x hx)
  · have hf' : ∀ x hx, ∃ y ∈ col' x, ι y = f x hx := fun x hx =>
      Finset.mem_map.1 (hcol x hx ▸ Finset.mem_pi.1 hf x hx)
    choose g hg hg' using hf'
    exact ⟨g, Finset.mem_pi.2 hg, funext₂ hg'⟩
  · refine (hF _ _ fun x hx => ?_).symm
    rw [dif_pos hx, dif_pos hx]

open scoped Classical in
/-- **The state sum with labels and states from smaller sets.** -/
theorem systemSum_of_embedding [Nonempty J] [Nonempty I₀] [Nonempty J'] [Nonempty I₀']
    (ρ : PathDegree W G) (T : TetraSystem W B) (ι : J' ↪ J) (f : I₀' ↪ I₀)
    {gp gn : StateSum.TetWeights k J I₀} {gp' gn' : StateSum.TetWeights k J' I₀'}
    {col : G → Finset J} {col' : G → Finset J'} {st : J → J → J → Finset I₀}
    {st' : J' → J' → J' → Finset I₀'} {d : J → k} {d' : J' → k} (c : k)
    (hgp : ∀ a b e a' b' e' i j l m, gp' a b e a' b' e' i j l m =
      gp (ι a) (ι b) (ι e) (ι a') (ι b') (ι e') (f i) (f j) (f l) (f m))
    (hgn : ∀ a b e a' b' e' i j l m, gn' a b e a' b' e' i j l m =
      gn (ι a) (ι b) (ι e) (ι a') (ι b') (ι e') (f i) (f j) (f l) (f m))
    (hcol : ∀ p ∈ T.edgeCentres, col (colourDeg ρ T p) = (col' (colourDeg ρ T p)).map ι)
    (hst : ∀ a b e, st (ι a) (ι b) (ι e) = (st' a b e).map f) (hd : ∀ j, d (ι j) = d' j) :
    systemSum ρ T gp gn col st d c = systemSum ρ T gp' gn' col' st' d' c := by
  refine congrArg (_ * ·) (assignSum_of_embedding ι hcol _ _ fun χ χ' hχ => ?_)
  have hE : ∀ t {a b}, a < b → χ (T.edgeCentre t a b) = ι (χ' (T.edgeCentre t a b)) :=
    fun t a b hab => hχ _ (T.mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => by rw [hχ p hp, hd])
    (assignSum_of_embedding f (fun p hp => ?_) _ _ fun s s' hs =>
      Finset.prod_congr rfl fun t _ => ?_)
  · obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hp
    have hlt : ∀ l l' : Fin 3, l < l' → j.succAbove l < j.succAbove l' := fun l l' h =>
      Fin.strictMono_succAbove j h
    rw [stateSet_faceCentre T st χ t j, stateSet_faceCentre T st' χ' t j,
      hE t (hlt 1 2 (by decide)), hE t (hlt 0 2 (by decide)), hE t (hlt 0 1 (by decide))]
    exact hst _ _ _
  · have hF : ∀ j, s (T.faceCentre t j) = f (s' (T.faceCentre t j)) := fun j =>
      hs _ (T.mem_faceCentres.2 ⟨t, j, rfl⟩)
    unfold cellWeight
    rw [hE t (show (0 : Fin 4) < 1 by decide), hE t (show (0 : Fin 4) < 2 by decide),
      hE t (show (1 : Fin 4) < 2 by decide), hE t (show (2 : Fin 4) < 3 by decide),
      hE t (show (1 : Fin 4) < 3 by decide), hE t (show (0 : Fin 4) < 3 by decide),
      hF 0, hF 1, hF 2, hF 3]
    cases T.positive t
    · exact (hgn _ _ _ _ _ _ _ _ _ _).symm
    · exact (hgp _ _ _ _ _ _ _ _ _ _).symm

end Map

namespace OpenBook.Presentation

open Stages

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G}
  {d₀ : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t₀ d₀ o g) [T2Space M] {C : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h)
  (ρ : PathDegree M G) {K : Type*} [Field K] {I I₀ : Type*} (gp gn : StateSum.TetWeights K I I₀)
  (col : G → Finset I) (st : I → I → I → Finset I₀) (dim : I → K)

open scoped Classical in
/-- The sum over the labels of the rim of the traces of the products of the operators of the row,
for the labels `slit` on the halves of the slits. -/
def rimRowSum (slit : ReshetikhinTuraev.Component w × Bool → I) : K :=
  ∑ r ∈ Fintype.piFinset (fun p => col (P.bindingDegree ρ (classEdge w (.inl p)))⁻¹),
    (∏ p, dim (r p)) *
      ∑ σ ∈ P.rowColourings hh ρ col st (Sum.elim r slit) 0,
        ∑ τ ∈ P.rowColourings hh ρ col st (Sum.elim r slit) 0,
          P.restKernel hh ρ gp gn col st dim (Sum.elim r slit) σ τ *
            StateSum.stepSum (P.rowColourings hh ρ col st (Sum.elim r slit))
              (P.letterKernel hh ρ gp gn col st dim (Sum.elim r slit)) 0 (bookWord w).length τ σ

end OpenBook.Presentation

section Rows

open OpenBook OpenBook.Cell
open OpenBook.Stages (bookLayering bookFlips bookSchedule bookWord)

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  {γ : Grading G C}

/-- The labels on the halves of the slits: of degree `1` on the lower halves and of the degree
inverse to that of the component on the upper ones. -/
def slitLabels {n : G → ℕ} {m : ℕ} {w : List (Fin (m - 1) × Bool)} (d : Component w → G)
    (i : Component w → Fin (n 1)) (j : ∀ c, Fin (n (d c)⁻¹))
    (z : Component w × Bool) : Σ g, Fin (n g) :=
  match z with
  | (c, false) => ⟨1, i c⟩
  | (c, true) => ⟨(d c)⁻¹, j c⟩

theorem slitLabels_injective {n : G → ℕ} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (d : Component w → G) :
    Function.Injective fun p : (Component w → Fin (n 1)) × ∀ c, Fin (n (d c)⁻¹) =>
      slitLabels d p.1 p.2 := fun _ _ h => Prod.ext
  (funext fun c => eq_of_heq (Sigma.mk.inj_iff.1 (congrFun h (c, false))).2)
  (funext fun c => eq_of_heq (Sigma.mk.inj_iff.1 (congrFun h (c, true))).2)

omit [IsAlgClosed k] in
open scoped Classical in
/-- A sum over the labels on the binding splits into the slits and the rim, the labels being
labels of some family that contains those of the degrees of the slits. -/
theorem sum_bindingLabels {n : G → ℕ} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (d : Component w → G) {J : Type*} {ι : J → Σ g, Fin (n g)} (hι : Function.Injective ι)
    (lab : (Component w → Fin (n 1)) → (∀ c, Fin (n (d c)⁻¹)) → Component w × Bool → J)
    (hlab : ∀ i j z, ι (lab i j z) = slitLabels d i j z)
    {A : Fin 6 ⊕ (Component w × Bool) → Finset J}
    (hA : ∀ z y, y ∈ A (.inr z) ↔ (ι y).1 = if z.2 then (d z.1)⁻¹ else 1)
    (F : (Fin 6 ⊕ (Component w × Bool) → J) → k) :
    ∑ β ∈ Fintype.piFinset A, F β =
      ∑ i : Component w → Fin (n 1), ∑ j : ∀ c, Fin (n (d c)⁻¹),
        ∑ r ∈ Fintype.piFinset (fun p => A (.inl p)), F (Sum.elim r (lab i j)) := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_product', eq_comm]
  refine Finset.sum_bij (fun q _ => Sum.elim q.2 (lab q.1.1 q.1.2)) (fun q hq => ?_)
    (fun q _ q' _ e => ?_) (fun β hβ => ?_) fun _ _ => rfl
  · refine Fintype.mem_piFinset.2 (Sum.rec (fun p => ?_) fun z => ?_)
    · exact Fintype.mem_piFinset.1 (Finset.mem_product.1 hq).2 p
    · obtain ⟨c, _ | _⟩ := z <;> simp [hA, hlab, slitLabels]
  · exact Prod.ext (slitLabels_injective d (funext fun z =>
      (hlab _ _ z).symm.trans ((congrArg ι (congrFun e (.inr z))).trans (hlab _ _ z))))
      (funext fun p => congrFun e (.inl p))
  · have hβ' : ∀ z, (ι (β (.inr z))).1 = if z.2 then (d z.1)⁻¹ else 1 := fun z =>
      (hA z _).1 (Fintype.mem_piFinset.1 hβ _)
    refine ⟨((fun c => Fin.cast (congrArg n (hβ' (c, false))) (ι (β (.inr (c, false)))).2,
      fun c => Fin.cast (congrArg n (hβ' (c, true))) (ι (β (.inr (c, true)))).2),
      fun p => β (.inl p)), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun p => Fintype.mem_piFinset.1 hβ _⟩, ?_⟩
    funext z
    rcases z with p | ⟨c, _ | _⟩
    · rfl
    · exact hι ((hlab _ _ _).trans (Sigma.ext (hβ' (c, false)).symm
        ((Fin.heq_ext_iff (congrArg n (hβ' (c, false)).symm)).2 rfl)))
    · exact hι ((hlab _ _ _).trans (Sigma.ext (hβ' (c, true)).symm
        ((Fin.heq_ext_iff (congrArg n (hβ' (c, true)).symm)).2 rfl)))

variable (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

open scoped Classical in
/-- **The rows of a presentation are absorbed**: in the label models of some finite sets of degrees
as large as wanted, for fixed labels on the halves of the slits the sum over the rim of the traces
of the products of the operators of the row is `D ^ 5` times the coloured trace of the braid at
the induced objects of the labels of every component, whenever the row is labelled by the
presentation. -/
def RowsAbsorbed [IsIdempotentComplete C]
    [∀ V : C, HasBiproduct (summand (S 1) (Grading.GCentre.duals (S 1)) V)]
    (cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A)
    {M : Type} [TopologicalSpace M] [T2Space M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold J ∞ M] {o : Manifold.Orientation J M} {g : C(M, X)} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {t : Fin m → G} {d : Component w → G}
    (P : Presentation φ w t d o g) (ht : wordRow d w (slotRow w t) = slotRow w t) : Prop :=
  letI := Grading.GCentre.rightRigid γ
  letI := Grading.GCentre.pivotal γ
  let Z := Grading.Crossing.structure' hγ.anchor cr
  let R := Reps.ofFamily hγ n S hS
  ∀ (ρ : PathDegree M G), P.IsRowLabelled ρ t d →
    ∀ (Cs : Fin (bookLayering w).flips → Set (page m)) (h : ℕ → page m → ℝ)
      (hh : IsHeights (fun l => (bookLayering w).quad l '' innerSquare) Cs h) (F₀ : Finset G),
    ∃ F : Finset G, F₀ ⊆ F ∧ ∀ (N : ℕ)
      (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)
      (i : Component w → Fin (n 1)) (j : ∀ c, Fin (n (d c)⁻¹))
      (σ : Component w × Bool → R.FinLabel F) (_ : ∀ z, R.incl F (σ z) = slitLabels d i j z)
      (hV : ∀ c, Z.grading.component (d c)
        (Grading.GCentre.induced (hS 1) (S 1 (i c) ⊗ ((S (d c)⁻¹ (j c))ᘁ : C)))),
    P.rimRowSum hh ρ (R.model hN).gp (R.model hN).gn
        (fun g => Finset.univ.filter fun l : R.FinLabel F => (R.incl F l).1 = g)
        (fun a b e => Finset.univ.filter fun l : Fin N =>
          (l : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e))
        (R.model hN).d σ =
      (∑ a, scalarDim k (S 1 a) ^ 2) ^ 5 *
        colouredBraidTrace Z w t d
          (fun c => Grading.GCentre.induced (hS 1) (S 1 (i c) ⊗ ((S (d c)⁻¹ (j c))ᘁ : C)))
          hV ht

open scoped Classical in
/-- **The value of a state sum theory at a presentation from the operators of the row.**  The
hypothesis is that the rows of the presentation are absorbed. -/
theorem stateSumValue_eq_xSurgeryValue_of_rows [IsIdempotentComplete C] [PathConnectedSpace X]
    [∀ V : C, HasBiproduct (summand (S 1) (Grading.GCentre.duals (S 1)) V)]
    (hdim : ∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)
    (cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A)
    {H : HQFT.{0} X x 2 k} (hH : IsStateSumTheory (gradedSimples hS) γ φ H)
    (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M) [ConnectedSpace W.toXCobordism.W]
    {m : ℕ} {w : List (Fin (m - 1) × Bool)} {t : Fin m → G} {d : Component w → G}
    (P : Presentation φ w t d (cobordismBordism W.toXCobordism).orientation
      W.toXCobordism.charMap)
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    let Z := Grading.Crossing.structure' hγ.anchor cr
    RowsAbsorbed hγ hS cr P ht →
    ∀ {N : G → ℕ} {R' : ∀ a, Fin (N a) → γ.GCentre}
      (hR : ∀ a, Z.grading.IsRepresentativeSimples k a (R' a)),
      (ExtendedHQFT.ofHQFT H).value W h₀ h₁ =
        xSurgeryValue k Z (∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) N R'
          (fun a => (hR a).mem) w t d ht := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro Z hrows N R' hR
  let R := Reps.ofFamily hγ n S hS
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  let V := cobordismBordism W.toXCobordism
  have : ConnectedSpace V.carrier := ‹ConnectedSpace W.toXCobordism.W›
  have : Nonempty R.Label := ⟨⟨1, ⟨0, (hS 1).nonempty⟩⟩⟩
  have hd := hdim
  simp only [StateSum.sphericalTrace_id] at hd ⊢
  have hbd : (𝓡∂ (2 + 1)).boundary V.carrier = ∅ := by
    have : IsEmpty W.toXCobordism.base₀.M := h₀
    have : IsEmpty W.toXCobordism.base₁.M := h₁
    show (𝓡∂ (2 + 1)).boundary W.toXCobordism.W = ∅
    rw [← W.toXCobordism.range_union, Set.range_eq_empty, Set.range_eq_empty, Set.union_empty]
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ∀ z, Path x z, δ₀ x = Path.refl x := by
    refine ⟨fun z => if h : z = x then (Path.refl x).cast rfl h else
      PathConnectedSpace.somePath x z, ?_⟩
    simp
  obtain ⟨l, hρ⟩ := P.exists_gauge_rowLabels ht δ₀ hδ₀
  choose δ Str hStr _ using fun q : Fin (bookFlips w).length =>
    exists_isStraightening (abs_slope_lt ((bookSchedule w).ratios q)) one_pos
  obtain ⟨Cs, h, hh, e, τ, r, hT, -⟩ := P.exists_timed hStr
  have he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier := by
    rw [hbd, Set.image_empty]
  have hfree : ∀ p, ((P.system hh hbd).map e he).mate p ≠ none := fun _ => Option.some_ne_none _
  have hreg := P.isRegular_system_map (he := he) hbd hStr hh hT
  refine (stateSumValue_eq_systemSum hγ hS hdim hH W h₀ h₁ δ₀ l P.homotopic hbd
    ((P.isGlued_system hh hbd).map e he) (hreg.isOriented hbd hfree)).trans ?_
  refine (systemSum_map ((mapDegree φ δ₀ P.toMap).gauge l) (P.isGlued_system hh hbd) e he hT.fixed
    _ _ _ _ _ _).trans ?_
  set ρ := (mapDegree φ δ₀ P.toMap).gauge l
  set D := ∑ i, scalarDim k (S 1 i) ^ 2 with hD
  have hcat : PivotalCategoryB.categoryDim k (S 1) = D := finsum_eq_sum_of_fintype _
  set T := P.system hh hbd
  obtain ⟨F, hF₀, hrow⟩ := hrows ρ hρ Cs h hh
    (insert 1 (Finset.univ.image fun c => (d c)⁻¹) ∪ T.edgeCentres.image (colourDeg ρ T))
  obtain ⟨N₀, hN₀⟩ := R.exists_rank_le F
  have hN : ∀ a b c, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N₀ + 1 := fun a b c =>
    (hN₀ a b c).trans (Nat.le_succ _)
  have hslit : ∀ (i : Component w → Fin (n 1)) (j : ∀ c, Fin (n (d c)⁻¹)) z,
      (slitLabels d i j z).1 ∈ F := fun i j z => by
    refine hF₀ (Finset.mem_union_left _ ?_)
    obtain ⟨c, _ | _⟩ := z
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  let lab : (Component w → Fin (n 1)) → (∀ c, Fin (n (d c)⁻¹)) →
      Component w × Bool → R.FinLabel F := fun i j z =>
    ⟨⟨_, hslit i j z⟩, (slitLabels d i j z).2⟩
  have : Nonempty (R.FinLabel F) :=
    ⟨⟨⟨1, hF₀ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩,
      ⟨0, (hS 1).nonempty⟩⟩⟩
  refine (systemSum_of_embedding ρ T ⟨R.incl F, R.incl_injective F⟩ Fin.valEmbedding
    (gp' := (R.model hN).gp) (gn' := (R.model hN).gn) (d' := (R.model hN).d)
    (col' := fun g => Finset.univ.filter fun l : R.FinLabel F => (R.incl F l).1 = g)
    (st' := fun a b e => Finset.univ.filter fun l : Fin (N₀ + 1) =>
      (l : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e)) _
    (fun _ _ _ _ _ _ _ _ _ _ => R.model_gp hN _ _ _ _ _ _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ _ _ => R.model_gn hN _ _ _ _ _ _ _ _ _ _)
    (fun p hp => ?_) (fun a b e => ?_) fun y => (R.model_d hN y).symm).trans ?_
  · ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Iff.trans R.mem_labelsOfDegree ⟨fun hy => ?_, fun ⟨y', h, e⟩ => e ▸ h⟩
    obtain ⟨y', rfl⟩ := R.exists_incl_eq F (j := y)
      (hy ▸ hF₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    exact ⟨y', hy, rfl⟩
  · ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun hy => ⟨⟨y, hy.trans_le (hN a b e)⟩, hy, rfl⟩, fun ⟨y', h, e⟩ => e ▸ h⟩
  have hA : ∀ z y, y ∈ (Finset.univ.filter fun l : R.FinLabel F =>
        (R.incl F l).1 = (P.bindingDegree ρ (classEdge w (.inr z)))⁻¹) ↔
      (R.incl F y).1 = if z.2 then (d z.1)⁻¹ else 1 := fun ⟨c, b⟩ y => by
    rw [Finset.mem_filter, show classEdge w (.inr (c, b)) = .inr (c.out, b) from rfl]
    cases b
    · simp [hρ.lower]
    · simp [hρ.upper, show Component.mk w c.out = c from Quotient.out_eq c]
  rw [P.systemSum_system_rows hh hbd, hcat,
    sum_bindingLabels (k := k) d (R.incl_injective F) lab (fun _ _ _ => rfl) hA]
  have hw : ∀ g a, R.weight ⟨g, a⟩ = scalarDim k (S g a) := fun g a =>
    StateSum.sphericalTrace_id k _
  have he' : ∀ c, d c = (1 : G) * ((d c)⁻¹)⁻¹ := fun c => by simp
  have hprod : ∀ i j (r : Fin 6 → R.FinLabel F),
      ∏ z, (R.model hN).d (Sum.elim r (lab i j) z) =
        ((∏ c, scalarDim k (S 1 (i c))) * ∏ c, scalarDim k (S (d c)⁻¹ (j c))) *
          ∏ p, (R.model hN).d (r p) := fun i j r => by
    rw [Fintype.prod_sum_type, mul_comm, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine congrArg (· * _) (Finset.prod_congr rfl fun c _ => ?_)
    rw [Fintype.prod_bool, mul_comm]
    exact congrArg₂ (· * ·) ((R.model_d hN _).trans (hw _ _)) ((R.model_d hN _).trans (hw _ _))
  refine Eq.trans (congrArg (D⁻¹ ^ _ * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => (Finset.sum_congr rfl fun r _ =>
      (congrArg (· * _) (hprod i j r)).trans (mul_assoc _ _ _)).trans
        ((Finset.mul_sum _ _ _).symm.trans (congrArg (_ * ·) (hrow (N₀ + 1) hN i j (lab i j)
          (fun _ => rfl) fun c => component_induced_tensor_rightDual (hS 1) ((hS 1).mem _)
            ((hS _).mem _) (he' c)))))) ?_
  simp only [← hD, mul_left_comm _ (D ^ 5), ← Finset.mul_sum]
  have hmod : Z.IsGModular := isGModular_gCentre hγ (hS 1) hd cr
  refine (congrArg (fun a => D ^ 5 * (D⁻¹ ^ (6 + 2 * Fintype.card (Component w)) * a))
    (sum_colouredBraidTrace_induced_tensor_rightDual ht hγ Z (fun _ _ => Iff.rfl) (hS 1) hmod hR
      hS (e := fun _ => 1) (e' := fun c => (d c)⁻¹) he')).trans ?_
  rw [xSurgeryValue,
    show neutralGaussSum Z (R' 1) (fun i => (hR 1).mem i) false = D from
      neutralGaussSum_gCentre hγ (hS 1) hd cr (hR 1) false, ← hD]
  simp only [← mul_assoc, ← zpow_natCast, inv_zpow', ← zpow_add₀ hd]
  congr 2
  push_cast
  ring

open scoped Classical in
/-- **The comparison when the rows of every presentation are absorbed**, with the closed values
spelled out. -/
theorem stateSumHQFT_iso_surgeryHQFT_of_rows {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x)
    {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (γ : Grading G C)
    (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)
    (hrows :
      haveI := hγ.hasFiniteBiproducts
      haveI := hγ.isIdempotentComplete
      ∀ (W : WeightedXCobordism X x) (m : ℕ) (w : List (Fin (m - 1) × Bool)) (t : Fin m → G)
        (d : Component w → G)
        (P : Presentation T.fundamentalGroupEquiv w t d
          (cobordismBordism W.toXCobordism).orientation W.toXCobordism.charMap)
        (ht : wordRow d w (slotRow w t) = slotRow w t),
        RowsAbsorbed hγ hS (fun g A => Grading.Crossing.ofAnchor (hγ.anchor g) A) P ht) :
    ∃ (Z : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ IsGCentreConstruction γ Z ∧ Z.IsGModular ∧
      IsNeutralRank Z (∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) ∧
      (∃ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H) ∧
      ∀ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        ∃ H' : HQFT.{0} X x 2 k,
          (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
            (h₁ : IsEmpty W.toXCobordism.xBase₁.M), ConnectedSpace W.toXCobordism.W →
            IsWeightedSurgeryInvariant Z
              (∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
              T.fundamentalGroupEquiv W.toXCobordism.orientation.toOrientation
              W.toXCobordism.charMap W.weight ((ExtendedHQFT.ofHQFT H').value W h₀ h₁)) ∧
          ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  have := hγ.hasFiniteBiproducts
  have := hγ.isIdempotentComplete
  have := T.isEilenbergMacLaneOne.1
  refine stateSumHQFT_iso_surgeryHQFT_of_values x T γ hγ n S hS hdim
    fun H hH W h₀ h₁ hW N R' hR m w t d h => ?_
  obtain ⟨P⟩ := nonempty_presentation T.fundamentalGroupEquiv w t d _ _ h
  exact stateSumValue_eq_xSurgeryValue_of_rows hγ hS hdim
    (fun g A => Grading.Crossing.ofAnchor (hγ.anchor g) A) hH W h₀ h₁ P h.1
    (hrows W m w t d P h.1) hR

end Rows

end DefectTQFT.SurgeryHQFT

end
