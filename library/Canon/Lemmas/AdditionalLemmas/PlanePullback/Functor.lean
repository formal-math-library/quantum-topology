import Canon.Lemmas.AdditionalLemmas.Planar.Basic
import Canon.Lemmas.AdditionalLemmas.PlanePullback.Framing
import Canon.Lemmas.AdditionalLemmas.PlanePullback.Intervals
import Canon.Lemmas.AdditionalLemmas.PlanePullback.PlaneMap

/-!
# Bordisms from planar functions

A bordism with a structure on its tangent bundle, which is a morphism of some dimension, is pulled
back along planar functions: this gives a map from the space of planar functions to the cells of the
space of bordisms in the last direction of the morphism and the next one.

## Main definitions

* `AdditionalLemmas.IsFold`: how the values of planar functions go to the coordinates of a bordism.
* `AdditionalLemmas.planarGraph`: the graph of the pullback.
* `AdditionalLemmas.planarBord`, `AdditionalLemmas.planarCellsBord`: the map to the space of bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherBord HigherCat AdditionalLemmas.PBordSegal
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

variable {m N l : ℕ} {p q : Fin N} {β : ℝ → ℝ} {c : ℝ}

/-- The map of boxes given by a planar function. -/
def planarMap (p q : Fin N) (β : ℝ → ℝ) (c : ℝ) {a b : ℕ} (P : PlanarSimplex a b l) :
    (Fin N → ℝ) → ExtSimplex l → Fin N → ℝ :=
  planeMap p q (fun x y s => β (y - P.φ s x)) fun _ _ => c

/-- The values of a planar function go along `β` to the `p`-th box coordinate of a bordism with the
intervals `J`, where all but those between `0` and `1` go to its cuts. Its `q`-th box coordinate is
the constant `c`. -/
structure IsFold {k : Fin N → ℕ} (J : ∀ i, IntSimplex (k i) l) (p q : Fin N) (β : ℝ → ℝ) (c : ℝ) :
    Prop where
  smooth : ContDiff ℝ ∞ β
  box : ∀ t s, (J p).a 0 s < β t ∧ β t < (J p).b (Fin.last _) s
  cut : ∀ t s, t ≤ 0 ∨ 1 ≤ t → β t ∈ cuts (J p) s
  deriv_ne_zero : ∀ t, deriv β t ≠ 0
  level : ∀ s, (J q).a 0 s < c ∧ c < (J q).b (Fin.last _) s

/-- The condition on the intervals does not depend on the parameters. -/
theorem IsFold.spatial {k : Fin N → ℕ} {J : ∀ i, IntSimplex (k i) l} (h : IsFold J p q β c)
    {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) : IsFold (fun i => (J i).spatial f) p q β c where
  smooth := h.smooth
  box t _ := h.box t _
  cut t _ := h.cut t _
  deriv_ne_zero := h.deriv_ne_zero
  level _ := h.level _

/-- The maps of boxes given by planar functions are transverse to bordisms. -/
theorem isBoxMap_planarMap (hp : (p : ℕ) + 1 = m) (hq : (q : ℕ) = m)
    {J : ∀ i, IntSimplex ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len l} (h : IsFold J p q β c)
    {K : SimplexCategory × SimplexCategory} (P : PlanarSimplex K.1.len K.2.len l) :
    IsBoxMap J (cellIntervals J (K := K) P.I P.J) (planarMap p q β c P) := by
  obtain ⟨hβ, hβ₀, hβ₁, hβ₂, hc⟩ := h
  have hpq : p ≠ q := fun h => by omega
  obtain ⟨Φ, hΦ, hΦφ⟩ := P.isSmooth
  have hφ : ∀ s, Differentiable ℝ (P.φ s) := fun s => by
    rw [← funext (hΦφ s)]
    exact (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hβ' : ∀ t, HasDerivAt β (deriv β t) t := fun t => (hβ.differentiable (by simp) t).hasDerivAt
  have hbox : ∀ z ∈ boxFamily (cellIntervals J (K := K) P.I P.J),
      (z.1 p, z.1 q) ∈ planarBox P.I P.J z.2 := fun z hz => by
    obtain ⟨h₁, h₂, -⟩ := cellIntervals_fst (J := J) (A := P.I) (B := P.J) hp z.2
    obtain ⟨h₃, h₄, -⟩ := cellIntervals_snd (J := J) (A := P.I) (B := P.J) hq z.2
    have hzp := hz p
    have hzq := hz q
    rw [h₁, h₂] at hzp
    rw [h₃, h₄] at hzq
    exact ⟨hzp, hzq⟩
  refine isBoxMap_planeMap (by omega) ⟨fun e => β (e.2.1 - Φ (e.2.2, e.1)), ?_, fun x y s => ?_⟩
    ⟨fun _ => c, contDiff_const, fun _ _ => rfl⟩ (fun z hz i => ?_) (fun z hz => ?_)
    (fun z hz i hi hzi => ?_) fun z hz => ?_
  · exact hβ.comp (contDiff_snd.fst.sub (hΦ.comp (contDiff_snd.snd.prodMk contDiff_fst)))
  · exact congrArg (fun z => β (y - z)) (hΦφ s x)
  · by_cases hiq : i = q
    · rw [hiq]
      simpa [planeMap] using hc z.2
    · by_cases hip : i = p
      · rw [hip]
        simpa [planeMap, hpq] using hβ₀ _ z.2
      · obtain ⟨h₁, h₂, -⟩ := cellIntervals_of_ne (J := J) (A := P.I) (B := P.J) (i := i)
          (fun h => hip (by omega)) (fun h => hiq (by omega)) z.2
        have hzi := hz i
        rw [h₁, h₂] at hzi
        simpa [planeMap, hip, hiq] using hzi
  · have h₀ : (cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) q = ⦋0⦌ :=
      Functor.congr_obj (cellIndexFunctor_snd hq) _
    have h₁ : Fin.last ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) q).len = 0 :=
      Fin.ext (congrArg SimplexCategory.len h₀)
    have h₂ := hz q
    rw [h₁] at h₂
    exact mem_iUnion.2 ⟨0, h₂.1.le, h₂.2.le⟩
  · by_cases hip : i = p
    · rw [hip, (cellIntervals_fst hp z.2).2.2] at hzi
      obtain ⟨j, hj⟩ := mem_iUnion.1 hzi
      rw [hip]
      simp only [planeMap, ne_eq, hpq, not_false_eq_true, Function.update_of_ne,
        Function.update_self]
      refine hβ₁ _ _ ((P.first_cut z.2 _ (hbox z hz) j hj.1 hj.2).imp ?_ ?_) <;> intro h <;>
        simp only at h <;> linarith
    · rw [(cellIntervals_of_ne (fun h => hip (by omega)) (fun h => hi (by omega)) z.2).2.2] at hzi
      simpa [planeMap, hip, hi] using hzi
  · by_cases h₁ : z.1 q - P.φ z.2 (z.1 p) ≤ 0 ∨ 1 ≤ z.1 q - P.φ z.2 (z.1 p)
    · exact .inl (hβ₁ _ _ h₁)
    · by_cases h₂ : z.1 q ∈ cuts (cellIntervals J (K := K) P.I P.J q) z.2
      · rw [(cellIntervals_snd hq z.2).2.2] at h₂
        obtain ⟨j, hj⟩ := mem_iUnion.1 h₂
        have h₃ : deriv (P.φ z.2) (z.1 p) ≠ 0 := by
          rcases P.second_cut z.2 _ (hbox z hz) j hj.1 hj.2 with h | h | h
          · exact absurd (.inl (by simp only at h; linarith)) h₁
          · exact absurd (.inr (by simp only at h; linarith)) h₁
          · exact h
        have h₄ := (hβ' (z.1 q - P.φ z.2 (z.1 p))).comp (z.1 p)
          ((hasDerivAt_const (z.1 p) (z.1 q)).sub (hφ z.2 (z.1 p)).hasDerivAt)
        refine .inr (.inl ?_)
        have h₅ : deriv (fun x => β (z.1 q - P.φ z.2 x)) (z.1 p) = _ := h₄.deriv
        rw [h₅]
        simpa using ⟨hβ₂ _, h₃⟩
      · have h₄ := (hβ' (z.1 q - P.φ z.2 (z.1 p))).comp (z.1 q)
          ((hasDerivAt_id (z.1 q)).sub_const (P.φ z.2 (z.1 p)))
        have h₅ : deriv (fun y => β (y - P.φ z.2 (z.1 p))) (z.1 q) = _ := h₄.deriv
        refine .inr (.inr ⟨h₂, ?_, deriv_const _ _⟩)
        rw [h₅]
        simpa using hβ₂ _

/-- The derivative of the map of boxes given by a planar function loses the direction `q` only. -/
theorem eq_zero_of_fderiv_planarMap (hpq : p ≠ q) (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ t, deriv β t ≠ 0)
    {a b : ℕ} (P : PlanarSimplex a b l) {κ : ℝ} (hκ : κ ≠ 0) (z : (Fin N → ℝ) × ExtSimplex l)
    {u v : Fin N → ℝ} (hv : v q = 1)
    (h : fderiv ℝ (planarMap p q β c P · z.2) z.1 u + (κ * u p) • v = 0) : u = 0 := by
  obtain ⟨Φ, hΦ, hΦφ⟩ := P.isSmooth
  have hG : Differentiable ℝ fun y : ℝ × ℝ => β (y.2 - P.φ z.2 y.1) := by
    simp only [← hΦφ]
    exact (hβ.comp (contDiff_snd.sub (hΦ.comp (contDiff_const.prodMk contDiff_fst)))).differentiable
      (by simp)
  have h₁ := fderiv_planeMap (G := fun x y s => β (y - P.φ s x)) (H := fun _ _ => c) (s := z.2)
    (t := z.1) (p := p) (q := q) (hG _) (differentiableAt_const c) u
  rw [show fderiv ℝ (planarMap p q β c P · z.2) z.1 u = _ from h₁] at h
  have hup : u p = 0 := by simpa [hv, hκ] using congrFun h q
  have huq : u q = 0 := by
    have h₂ : HasDerivAt (fun y => β (y - P.φ z.2 (z.1 p))) _ (z.1 q) :=
      ((hβ.differentiable (by simp) (z.1 q - P.φ z.2 (z.1 p))).hasDerivAt).comp (z.1 q)
        ((hasDerivAt_id (z.1 q)).sub_const (P.φ z.2 (z.1 p)))
    have h₃ := congrFun h p
    simp only [Pi.add_apply, ne_eq, hpq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, hup, mul_zero, zero_add, zero_smul, Pi.zero_apply, add_zero, h₂.deriv,
      mul_one, mul_eq_zero, hβ', false_or] at h₃
    exact h₃
  funext j
  by_cases hjq : j = q
  · rw [hjq, huq, Pi.zero_apply]
  · by_cases hjp : j = p
    · rw [hjp, hup, Pi.zero_apply]
    · simpa [hjq, hjp, hup] using congrFun h j

variable {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}

/-- The `q`-th direction of a cell has a single interval. -/
theorem len_cellIndexFunctor_snd (hq : (q : ℕ) = m) :
    ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) q).len = 0 :=
  congrArg SimplexCategory.len (Functor.congr_obj (cellIndexFunctor_snd hq) _)

/-- The graph of the pullback of a bordism along a planar function. -/
def planarGraph (hq : (q : ℕ) = m)
    (f : StableStrSimplex F E n N (fun i => ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len) 0)
    (p : Fin N) (β : ℝ → ℝ) (c κ : ℝ) {a b : ℕ} (P : PlanarSimplex a b l) :
    Set (GraphInf F E N l) :=
  shear (planarMap p q β c P) (fun _ _ => κ • ContinuousLinearMap.proj p)
    (exists_isField f (len_cellIndexFunctor_snd hq)).choose ⁻¹' f.1.2

/-- **The bordisms given by planar functions.** -/
def planarBord (hp : (p : ℕ) + 1 = m) (hq : (q : ℕ) = m)
    (f : StableStrSimplex F E n N (fun i => ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len) 0)
    (h : IsFold f.1.1 p q β c) {κ : ℝ} (hκ : κ ≠ 0) :
    planar ⟶ (cellIndexFunctor m N).op ⋙ PBordStr F E n N where
  app K :=
    { app := fun L => ↾fun (P : PlanarSimplex K.unop.1.len K.unop.2.len L.unop.len) =>
        ⟨(cellIntervals (fun i => (f.1.1 i).spatial fun _ => 0) (K := K.unop) P.I P.J,
          {z | z.1.1.2 ∈ boxFamily (cellIntervals (fun i => (f.1.1 i).spatial fun _ => 0)
            (K := K.unop) P.I P.J) ∧ z ∈ planarGraph hq f p β c κ P}),
          (exists_isField f (len_cellIndexFunctor_snd hq)).choose_spec
            (isBoxMap_planarMap hp hq (h.spatial _) P) (by fun_prop) fun z _ u v hv h' =>
              eq_zero_of_fderiv_planarMap (fun h => by omega) h.smooth h.deriv_ne_zero P hκ z hv h'⟩
      naturality := fun L L' g => by
        ext P : 3
        have hI := funext fun i => cellIntervals_spatial (K := K.unop)
          (J := fun i => (f.1.1 i).spatial fun _ => 0) (A := P.I) (B := P.J) g.unop.toOrderHom i
        simp only [← IntSimplex.spatial_comp] at hI
        exact Subtype.ext (Prod.ext hI.symm (congrArg (fun I => {z : GraphInf F E N _ |
          z.1.1.2 ∈ boxFamily I ∧ z ∈ planarGraph hq f p β c κ
            (P.spatial g.unop.toOrderHom)}) hI.symm)) }
  naturality K K' g := by
    ext L P : 4
    have hI := funext fun i => cellIntervals_reindex
      (J := fun i => (f.1.1 i).spatial fun _ => 0) (A := P.I) (B := P.J) g.unop i
    refine Subtype.ext (Prod.ext hI.symm (Set.ext fun z =>
      ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => ?_⟩))
    · have h₃ := (congrArg (z.1.1.2 ∈ boxFamily ·) hI).mpr h₁
      exact ⟨⟨boxFamily_reindex_subset _ _ h₃, h₂⟩, h₃⟩
    · exact ⟨(congrArg (z.1.1.2 ∈ boxFamily ·) hI).mp h₂, h₁.2⟩

/-- The bordisms given by planar functions, as a map of bisimplicial spaces to the cells. -/
def planarCellsBord (hp : (p : ℕ) + 1 = m) (hq : (q : ℕ) = m)
    (f : StableStrSimplex F E n N (fun i => ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len) 0)
    (h : IsFold f.1.1 p q β c) {κ : ℝ} (hκ : κ ≠ 0) :
    planarCells ⟶ NUpleSimplicialSpace.cells m (PBordStr F E n N) :=
  Functor.curry.map (Functor.whiskerLeft _ (planarBord hp hq f h hκ))

end AdditionalLemmas
