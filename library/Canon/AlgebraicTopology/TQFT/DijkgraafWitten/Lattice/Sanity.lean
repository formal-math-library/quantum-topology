import Canon.Lemmas.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.Topology.EMetricSpace.Paracompact
import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Lattice
import Mathlib.Tactic.Group
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.Normed.Lp.lpSpace

section

open Finset CategoryTheory Simplicial AbstractSimplicialComplex DijkgraafWitten

noncomputable section

universe u

namespace DijkgraafWittenLatticeSanity

section LatticeGaugeField

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]

private theorem pair_mem_of_triple_mem {i j k : ι} (hT : ({i, j, k} : Finset ι) ∈ K) :
    ({i, j} : Finset ι) ∈ K ∧ ({j, k} : Finset ι) ∈ K ∧ ({k, i} : Finset ι) ∈ K := by
  have h : ∀ s : Finset ι, s ⊆ {i, j, k} → s.Nonempty → s ∈ K :=
    fun s hs hne ↦ K.isRelLowerSet_faces.mem_of_le hT hs hne
  refine ⟨h _ ?_ (insert_nonempty _ _), h _ ?_ (insert_nonempty _ _),
    h _ ?_ (insert_nonempty _ _)⟩ <;>
    · intro x; simp only [mem_insert, mem_singleton]; tauto

/-- Under a gauge transformation the curvature of a 2-simplex is conjugated by `h i`. -/
theorem curvature_gaugeTransform (h : ι → G) (g : K.LatticeGaugeField G) {i j k : ι}
    (hT : ({i, j, k} : Finset ι) ∈ K) :
    (g.gaugeTransform h).curvature i j k = h i * g.curvature i j k * (h i)⁻¹ := by
  obtain ⟨hij, hjk, hki⟩ := pair_mem_of_triple_mem hT
  simp only [LatticeGaugeField.curvature, LatticeGaugeField.gaugeTransform, if_pos hij,
    if_pos hjk, if_pos hki]
  group

/-- A pure gauge field `h i * (h j)⁻¹` is flat. -/
theorem isFlat_gaugeTransform_one (h : ι → G) :
    ((1 : K.LatticeGaugeField G).gaugeTransform h).IsFlat := by
  intro i j k hT
  obtain ⟨hij, hjk, hki⟩ := pair_mem_of_triple_mem hT
  simp only [LatticeGaugeField.curvature, LatticeGaugeField.gaugeTransform, if_pos hij,
    if_pos hjk, if_pos hki]
  show h i * 1 * (h j)⁻¹ * (h j * 1 * (h k)⁻¹) * (h k * 1 * (h i)⁻¹) = 1
  group

/-- Flatness is the composition law `g i j * g j k = g i k` on 2-simplices. -/
theorem isFlat_iff (g : K.LatticeGaugeField G) :
    g.IsFlat ↔ ∀ i j k, ({i, j, k} : Finset ι) ∈ K → g i j * g j k = g i k := by
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦
    imp_congr_right fun _ ↦ ?_
  rw [LatticeGaugeField.curvature, g.map_swap i k, mul_inv_eq_one]

/-- A lattice with no links (only vertices) carries only the trivial gauge field. -/
theorem eq_one_of_bot (g : (⊥ : AbstractSimplicialComplex ι).LatticeGaugeField G) : g = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; exact g.map_self i
  · refine g.map_of_notMem i j ?_
    rintro ⟨v, hv⟩
    have hi : i ∈ ({v} : Finset ι) := hv ▸ mem_insert_self i {j}
    have hj : j ∈ ({v} : Finset ι) := hv ▸ mem_insert_of_mem (mem_singleton_self j)
    exact hij ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)

end LatticeGaugeField

/-- The hollow triangle: the boundary of the 2-simplex on `Fin 3` (faces of size `≤ 2`). -/
def hollowTriangle : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := fun _ hs ↦
    ⟨hs.1, fun _ hts ht ↦ ⟨ht, (card_le_card hts).trans hs.2⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, by simp only [card_singleton, Nat.one_le_ofNat]⟩

/-- The link variable `-1` on the edge `{0, 1}`, `1` elsewhere. -/
def edgeFieldValue (i j : Fin 3) : ℤˣ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 else 1

/-- `edgeFieldValue` as a gauge field on the full triangle. -/
def fullField : (⊤ : AbstractSimplicialComplex (Fin 3)).LatticeGaugeField ℤˣ where
  toFun := edgeFieldValue
  map_self := by decide
  map_swap := by decide
  map_of_notMem i j h := absurd (show ({i, j} : Finset (Fin 3)).Nonempty from insert_nonempty _ _) h

/-- `edgeFieldValue` as a gauge field on the hollow triangle. -/
def hollowField : hollowTriangle.LatticeGaugeField ℤˣ where
  toFun := edgeFieldValue
  map_self := by decide
  map_swap := by decide
  map_of_notMem i j h := absurd ⟨insert_nonempty _ _, (card_insert_le i {j}).trans
    (by simp only [card_singleton, Nat.reduceAdd, Std.le_refl])⟩ h

/-- On the filled triangle the field with holonomy `-1` around the boundary is not flat. -/
theorem not_isFlat_fullField : ¬ fullField.IsFlat := by
  intro h
  have := h 0 1 2 (show ({0, 1, 2} : Finset (Fin 3)).Nonempty from insert_nonempty _ _)
  revert this; decide

/-- On the hollow triangle the same field is flat: there is no 2-simplex to carry curvature. -/
theorem isFlat_hollowField : hollowField.IsFlat := by
  intro i j k hmem
  have h2 : ({i, j, k} : Finset (Fin 3)).card ≤ 2 := hmem.2
  clear hmem
  revert i j k h2; decide

section Holonomy

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
  (U : UniversalPrincipalBundle G) {e₀ : U.E}

/-- The projection to `BG` of a path in `EG`. -/
def projPath (c' : C(stdSimplex ℝ (Fin 2), U.E)) : C(stdSimplex ℝ (Fin 2), U.base) :=
  ⟨fun t ↦ Quotient.mk _ (c' t), continuous_quotient_mk'.comp c'.continuous⟩

/-- For discrete `G`, the holonomy of a path in `BG` is unique. -/
theorem isHolonomy_unique {c : C(stdSimplex ℝ (Fin 2), U.base)} {g g' : G}
    (h : U.IsHolonomy e₀ c g) (h' : U.IsHolonomy e₀ c g') : g = g' := by
  obtain ⟨c₁, hc₁, h₁0, h₁1⟩ := h
  obtain ⟨c₂, hc₂, h₂0, h₂1⟩ := h'
  obtain ⟨τ, hτc, hτ⟩ := U.exists_translation
  have hmem : ∀ t, Quotient.mk (MulAction.orbitRel G U.E) (c₁ t) = Quotient.mk _ (c₂ t) :=
    fun t ↦ (hc₁ t).trans (hc₂ t).symm
  let f : stdSimplex ℝ (Fin 2) → G := fun t ↦ τ ⟨(c₁ t, c₂ t), hmem t⟩
  have hf : Continuous f := hτc.comp ((c₁.continuous.prodMk c₂.continuous).subtype_mk _)
  have hconst : f (stdSimplex.vertex 0) = f (stdSimplex.vertex 1) :=
    PreconnectedSpace.constant inferInstance hf
  have e0 : f (stdSimplex.vertex 0) • c₁ (stdSimplex.vertex 0) = c₂ (stdSimplex.vertex 0) :=
    hτ _
  have e1 : f (stdSimplex.vertex 1) • c₁ (stdSimplex.vertex 1) = c₂ (stdSimplex.vertex 1) :=
    hτ _
  rw [h₁0, h₂0] at e0
  rw [h₁1, h₂1, ← hconst, U.free _ _ e0, one_smul] at e1
  have : (g'⁻¹ * g) • e₀ = e₀ := by rw [mul_smul, e1, inv_smul_smul]
  exact (inv_mul_eq_one.mp (U.free _ _ this)).symm

/-- A path in `BG` lifting to `EG` from `e₀` to `g • e₀` has holonomy `g`. -/
theorem holonomy_projPath (c' : C(stdSimplex ℝ (Fin 2), U.E)) (g : G)
    (h0 : c' (stdSimplex.vertex 0) = e₀)
    (h1 : c' (stdSimplex.vertex 1) = g • e₀) : U.holonomy e₀ (projPath U c') = g :=
  isHolonomy_unique U (Classical.epsilon_spec ⟨g, c', fun _ ↦ rfl, h0, h1⟩)
    ⟨c', fun _ ↦ rfl, h0, h1⟩

/-- If `γ` along the edge `e i j` lifts from `e₀` to `g • e₀`, the extracted `g i j`
is `g`. -/
theorem latticeGaugeField_eq {ι M : Type*} [TopologicalSpace M] (γ : C(M, U.base))
    (e : ι → ι → C(stdSimplex ℝ (Fin 2), M)) (i j : ι)
    (c' : C(stdSimplex ℝ (Fin 2), U.E)) (g : G) (hc : ∀ t, Quotient.mk _ (c' t) = γ (e i j t))
    (h0 : c' (stdSimplex.vertex 0) = e₀)
    (h1 : c' (stdSimplex.vertex 1) = g • e₀) :
    U.latticeGaugeField e₀ γ e i j = g := by
  have : γ.comp (e i j) = projPath U c' := ContinuousMap.ext fun t ↦ (hc t).symm
  rw [UniversalPrincipalBundle.latticeGaugeField, this]
  exact holonomy_projPath U c' g h0 h1

/-- The constant classifying map at `*` has the trivial lattice gauge field. -/
theorem latticeGaugeField_const {ι M : Type*} [TopologicalSpace M]
    (e : ι → ι → C(stdSimplex ℝ (Fin 2), M)) (i j : ι) :
    U.latticeGaugeField e₀ (ContinuousMap.const M (Quotient.mk _ e₀ : U.base)) e i j = 1 :=
  latticeGaugeField_eq U _ e i j (ContinuousMap.const _ e₀) 1 (fun _ ↦ rfl) rfl
    (one_smul _ _).symm

omit [DiscreteTopology G] in
/-- For a flat field, the canonical simplex restricts on the edge `[v₀, v₂]` to
`u_{g v₀ v₂}`. -/
theorem simplex_restrict_zero_two (F : U.CanonicalFillings e₀) {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (g : K.LatticeGaugeField G) (T : Finset ι)
    (hT : T.card = 4)
    (hflat : g (T.orderEmbOfFin hT 0) (T.orderEmbOfFin hT 1) *
      g (T.orderEmbOfFin hT 1) (T.orderEmbOfFin hT 2) =
        g (T.orderEmbOfFin hT 0) (T.orderEmbOfFin hT 2)) :
    ContinuousMap.restrictSimplex (F.simplex g T hT) ![0, 2] =
      F.path (g (T.orderEmbOfFin hT 0) (T.orderEmbOfFin hT 2)) := by
  have hf : (![0, 1, 2] : Fin 3 → Fin 4) ∘ ![0, 2] = ![0, 2] := by
    funext i; fin_cases i <;> rfl
  have hc : ∀ σ : C(stdSimplex ℝ (Fin 4), U.base),
      ContinuousMap.restrictSimplex σ ![0, 2] =
        ContinuousMap.restrictSimplex
          (ContinuousMap.restrictSimplex σ ![0, 1, 2]) ![0, 2] := by
    intro σ; ext t
    simp only [ContinuousMap.restrictSimplex, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, stdSimplex.map_comp_apply, hf]
  rw [hc]
  simp only [UniversalPrincipalBundle.CanonicalFillings.simplex]
  rw [(F.fill₃_face _ _ _).2.2.2, (F.fill₂_edge _ _).2.2, hflat]

/-- Restricting to the face `f` and then to the face `f'` of it is restricting to `f ∘ f'`. -/
theorem restrictSimplex_restrictSimplex {X : Type*} [TopologicalSpace X] {l m n : ℕ}
    (σ : C(stdSimplex ℝ (Fin n), X)) (f : Fin m → Fin n) (f' : Fin l → Fin m) :
    ContinuousMap.restrictSimplex (ContinuousMap.restrictSimplex σ f) f' =
      ContinuousMap.restrictSimplex σ (f ∘ f') := by
  ext t
  simp only [ContinuousMap.restrictSimplex, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, stdSimplex.map_comp_apply]

/-- Restricting to the face spanned by all the vertices, in order, does nothing. -/
theorem restrictSimplex_id {X : Type*} [TopologicalSpace X] {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin n), X)) : ContinuousMap.restrictSimplex σ id = σ := by
  ext t
  simp only [ContinuousMap.restrictSimplex, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, stdSimplex.map_id_apply]

omit [DiscreteTopology G] in
/-- The face `[v₁, v₂, v₃]` of the canonical simplex is `v(g v₁ v₂, g v₂ v₃)`, flat or
not. -/
theorem simplex_restrict_one_two_three (F : U.CanonicalFillings e₀) {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (g : K.LatticeGaugeField G) (T : Finset ι)
    (hT : T.card = 4) :
    ContinuousMap.restrictSimplex (F.simplex g T hT) ![1, 2, 3] =
      F.fill₂ (g (T.orderEmbOfFin hT 1) (T.orderEmbOfFin hT 2))
        (g (T.orderEmbOfFin hT 2) (T.orderEmbOfFin hT 3)) :=
  (F.fill₃_face _ _ _).1

omit [DiscreteTopology G] in
/-- The trivial field gets the filling `w(1, 1, 1)` on every tetrahedron. -/
theorem simplex_one (F : U.CanonicalFillings e₀) {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (T : Finset ι) (hT : T.card = 4) :
    F.simplex (1 : K.LatticeGaugeField G) T hT = F.fill₃ 1 1 1 :=
  rfl

omit [DiscreteTopology G] in
/-- Both ends of `u_g` are the base point `* = [e₀]` (helper for `onFace_eq`). -/
private theorem path_vertex (F : U.CanonicalFillings e₀) (g : G) (i : Fin 2) :
    F.path g (stdSimplex.vertex i) = Quotient.mk _ e₀ := by
  obtain ⟨c, hc, h0, h1⟩ := F.isHolonomy_path g
  rw [← hc]
  fin_cases i
  · exact congrArg _ h0
  · exact (congrArg _ h1).trans (Quotient.sound (MulAction.mem_orbit _ g))

omit [DiscreteTopology G] in
/-- A codimension-one face of the canonical map of a flat simplex is the canonical map of the
face (helper for `onFace_eq`). -/
private theorem restrictSimplex_piece_succAbove (F : U.CanonicalFillings e₀) {n : ℕ}
    (hn : n + 1 ≤ 4)
    (a : Fin (n + 1) → Fin (n + 1) → G) (ha : ∀ i j k, a i j * a j k = a i k)
    (k : Fin (n + 1)) :
    (F.piece (n + 1) a).restrictSimplex k.succAbove =
      F.piece n fun i j ↦ a (k.succAbove i) (k.succAbove j) := by
  obtain _ | _ | _ | _ | n := n
  · ext p
    have := p.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at this
  · ext p
    have hp : p = stdSimplex.vertex 0 := by
      ext j
      fin_cases j
      have h := p.2.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      show _ = (Pi.single (0 : Fin (0 + 1)) (1 : ℝ) : Fin (0 + 1) → ℝ) 0
      rw [Pi.single_eq_same]
      exact h
    subst hp
    show F.path (a 0 1) (stdSimplex.map k.succAbove (stdSimplex.vertex 0)) = _
    rw [stdSimplex.map_vertex]
    exact path_vertex U F _ _
  · fin_cases k
    · have e : (Fin.succAbove 0 : Fin 2 → Fin 3) = ![1, 2] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.zero_eta, e]
      exact (F.fill₂_edge _ _).2.1
    · have e : (Fin.succAbove 1 : Fin 2 → Fin 3) = ![0, 2] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.mk_one, e]
      exact (F.fill₂_edge _ _).2.2.trans (congrArg F.path (ha 0 1 2))
    · have e : (Fin.succAbove 2 : Fin 2 → Fin 3) = ![0, 1] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.reduceFinMk, e]
      exact (F.fill₂_edge _ _).1
  · fin_cases k
    · have e : (Fin.succAbove 0 : Fin 3 → Fin 4) = ![1, 2, 3] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.zero_eta, e]
      exact (F.fill₃_face _ _ _).1
    · have e : (Fin.succAbove 1 : Fin 3 → Fin 4) = ![0, 2, 3] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.mk_one, e]
      exact (F.fill₃_face _ _ _).2.1.trans (congrArg (F.fill₂ · _) (ha 0 1 2))
    · have e : (Fin.succAbove 2 : Fin 3 → Fin 4) = ![0, 1, 3] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.reduceFinMk, e]
      exact (F.fill₃_face _ _ _).2.2.1.trans (congrArg (F.fill₂ _) (ha 1 2 3))
    · have e : (Fin.succAbove 3 : Fin 3 → Fin 4) = ![0, 1, 2] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.reduceFinMk, e]
      exact (F.fill₃_face _ _ _).2.2.2
  · omega

omit [DiscreteTopology G] in
/-- Every face of the canonical map of a flat simplex (of dimension at most 3) is the canonical
map of the face (helper for `onFace_eq`). -/
private theorem restrictSimplex_piece (F : U.CanonicalFillings e₀) {m n : ℕ} (hn : n ≤ 4)
    (a : Fin n → Fin n → G)
    (ha : ∀ i j k, a i j * a j k = a i k) (f : Fin m → Fin n) (hf : StrictMono f) :
    (F.piece n a).restrictSimplex f = F.piece m fun i j ↦ a (f i) (f j) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by
      simpa only [Fintype.card_fin, Fintype.card_eq_zero, nonpos_iff_eq_zero] using
        Fintype.card_le_of_injective f hf.injective
    ext p
    have := p.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at this
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn
      obtain rfl : f = id := by
        rw [orderEmbOfFin_unique (card_fin _) (fun _ ↦ mem_univ _) hf,
          ← orderEmbOfFin_unique (card_fin _) (fun _ ↦ mem_univ _) strictMono_id]
      ext p
      simp only [ContinuousMap.restrictSimplex, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, stdSimplex.map_id_apply, id]
    · obtain ⟨k, hk⟩ : ∃ k, ∀ i, f i ≠ k := by
        by_contra h
        push Not at h
        have := Fintype.card_le_of_surjective f fun k ↦ (h k).imp fun _ ↦ id
        have := Fintype.card_le_of_injective f hf.injective
        simp only [Fintype.card_fin] at *
        omega
      choose f' hf' using fun i ↦ Fin.exists_succAbove_eq (hk i)
      have hf'm : StrictMono f' := fun i j hij ↦
        (Fin.strictMono_succAbove k).lt_iff_lt.1 (by rw [hf', hf']; exact hf hij)
      have hff' : f = k.succAbove ∘ f' := funext fun i ↦ (hf' i).symm
      have hcomp : (F.piece (n + 1) a).restrictSimplex f =
          ((F.piece (n + 1) a).restrictSimplex k.succAbove).restrictSimplex f' := by
        ext p
        simp only [ContinuousMap.restrictSimplex, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, stdSimplex.map_comp_apply, hff']
      rw [hcomp, restrictSimplex_piece_succAbove U F (by omega) a ha k,
        ih (by omega) (fun i j ↦ a (k.succAbove i) (k.succAbove j))
        (fun i j l ↦ ha _ _ _) f' hf'm]
      simp only [hff', Function.comp_apply]

omit [DiscreteTopology G] in
/-- For a flat field on a complex `K` of dimension at most 3, reading the canonical map on any
face `T` containing the support of `x` gives the same point as reading it on the support
itself: the pieces of the canonical map agree on common faces. -/
theorem onFace_eq (F : U.CanonicalFillings e₀) {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (g : K.LatticeGaugeField G) (hg : g.IsFlat)
    (hK : ∀ s ∈ K, s.card ≤ 4) {T : Finset ι} (hTK : T ∈ K) {n : ℕ} (hT : T.card = n)
    (x : K.Realization) (hx : x.1.support ⊆ T) :
    F.onFace g T hT x hx = F.onFace g x.1.support rfl x subset_rfl := by
  set S := x.1.support with hS
  let e := T.orderIsoOfFin hT
  let f : Fin S.card → Fin n := fun i ↦
    e.symm ⟨S.orderEmbOfFin rfl i, hx (S.orderEmbOfFin_mem rfl i)⟩
  have hvf : ∀ i, T.orderEmbOfFin hT (f i) = S.orderEmbOfFin rfl i := fun i ↦ by
    rw [← coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hf : StrictMono f := fun i j hij ↦ e.symm.strictMono <| by
    show S.orderEmbOfFin rfl i < S.orderEmbOfFin rfl j
    exact (S.orderEmbOfFin rfl).strictMono hij
  have hbary : Realization.bary T hT x hx =
      stdSimplex.map f (Realization.bary S rfl x subset_rfl) := by
    ext j
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [sum_eq_single_of_mem i ?_ ?_]
      rotate_left
      · simp only [mem_filter, mem_univ, true_and]
      · intro b hb hne
        simp only [mem_filter, mem_univ, true_and] at hb
        exact absurd (hf.injective hb) hne
      show (x.1 : ι →₀ ℝ) (T.orderEmbOfFin hT (f i)) = (x.1 : ι →₀ ℝ) (S.orderEmbOfFin rfl i)
      rw [hvf]
    · push Not at hj
      rw [sum_eq_zero fun i hi ↦ absurd (mem_filter.1 hi).2 (hj i)]
      show (x.1 : ι →₀ ℝ) (T.orderEmbOfFin hT j) = 0
      refine Finsupp.notMem_support_iff.1 fun hmem ↦ ?_
      obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨_, hmem⟩
      refine hj i ((T.orderEmbOfFin hT).injective ?_)
      rw [hvf, ← coe_orderIsoOfFin_apply, hi]
  have hflat : ∀ i j k, g (T.orderEmbOfFin hT i) (T.orderEmbOfFin hT j) *
      g (T.orderEmbOfFin hT j) (T.orderEmbOfFin hT k) =
        g (T.orderEmbOfFin hT i) (T.orderEmbOfFin hT k) := fun i j k ↦
    (isFlat_iff g).1 hg _ _ _ (K.isRelLowerSet_faces.mem_of_le hTK (fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact T.orderEmbOfFin_mem hT _) (insert_nonempty _ _))
  rw [UniversalPrincipalBundle.CanonicalFillings.onFace, hbary]
  change (F.piece n _).restrictSimplex f (Realization.bary S rfl x subset_rfl) = _
  rw [restrictSimplex_piece U F (hT ▸ hK T hTK) _ hflat f hf]
  simp only [hvf]
  rfl

omit [DiscreteTopology G] in
/-- On each tetrahedron `T` of `K`, the canonical classifying map restricts to the canonical
3-simplex `F.simplex g T = w(g v₀v₁, g v₁v₂, g v₂v₃)`. -/
theorem canonicalMap_comp_simplexMap (F : U.CanonicalFillings e₀) {ι : Type*} [LinearOrder ι]
    [Finite ι] {K : AbstractSimplicialComplex ι} (hK : ∀ s ∈ K, s.card ≤ 4)
    (g : K.LatticeGaugeField G) (hg : g.IsFlat)
    {T : Finset ι} (hTK : T ∈ K) (hT : T.card = 4) :
    (F.canonicalMap hK g hg).comp (simplexMap hTK hT) = F.simplex g T hT := by
  ext p
  have hval : ∀ i, ((simplexMap hTK hT p).1 : ι →₀ ℝ) i =
      ∑ j, p j * Finsupp.single (T.orderEmbOfFin hT j) (1 : ℝ) i := fun i ↦ by
    show (∑ j, p j • Finsupp.single (T.orderEmbOfFin hT j) (1 : ℝ) : ι →₀ ℝ) i = _
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hsub : (simplexMap hTK hT p).1.support ⊆ T := fun i hi ↦ by
    rw [Finsupp.mem_support_iff, hval] at hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    by_contra hiT
    refine hj ?_
    rw [Finsupp.single_apply,
      if_neg fun h : T.orderEmbOfFin hT j = i ↦ hiT (h ▸ T.orderEmbOfFin_mem hT j), mul_zero]
  have hb : Realization.bary T hT (simplexMap hTK hT p) hsub = p := by
    ext j
    show ((simplexMap hTK hT p).1 : ι →₀ ℝ) (T.orderEmbOfFin hT j) = p j
    rw [hval, Finset.sum_eq_single j]
    · rw [Finsupp.single_apply, if_pos rfl, mul_one]
    · intro b _ hbj
      rw [Finsupp.single_apply, if_neg fun h ↦ hbj ((T.orderEmbOfFin hT).injective h), mul_zero]
    · intro h; exact absurd (mem_univ j) h
  show F.onFace g _ rfl _ subset_rfl = _
  rw [← onFace_eq U F g hg hK hTK hT _ hsub, UniversalPrincipalBundle.CanonicalFillings.onFace,
    hb]
  rfl

omit [DiscreteTopology G] in
/-- The canonical classifying map sends every vertex `i` of `K` to the base point `* = [e₀]`:
composed with the characteristic map of the 0-simplex `{i}` it is constant at `*`. -/
theorem canonicalMap_comp_simplexMap_singleton (F : U.CanonicalFillings e₀) {ι : Type*}
    [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι} (hK : ∀ s ∈ K, s.card ≤ 4)
    (g : K.LatticeGaugeField G) (hg : g.IsFlat) (i : ι) :
    (F.canonicalMap hK g hg).comp (simplexMap (K.singleton_mem i) (card_singleton i)) =
      ContinuousMap.const _ (Quotient.mk _ e₀) := by
  ext p
  have hsub : (simplexMap (K.singleton_mem i) (card_singleton i) p).1.support ⊆ {i} :=
    fun j hj ↦ by
      by_contra hji
      refine Finsupp.mem_support_iff.1 hj ?_
      show (∑ l, p l • Finsupp.single (({i} : Finset ι).orderEmbOfFin (card_singleton i) l)
        (1 : ℝ) : ι →₀ ℝ) j = 0
      simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      refine sum_eq_zero fun l _ ↦ ?_
      rw [Finsupp.single_apply, if_neg fun h : ({i} : Finset ι).orderEmbOfFin _ l = j ↦
        hji (h ▸ orderEmbOfFin_mem _ _ l), mul_zero]
  show F.onFace g _ rfl _ subset_rfl = _
  rw [← onFace_eq U F g hg hK (K.singleton_mem i) (card_singleton i) _ hsub]
  rfl

end Holonomy

section Weights

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {G A : Type*} [Group G]
  [CommGroup A]

/-- The trivial cochain gives weight `1` to every tetrahedron. -/
theorem tetrahedronWeight_one (g : K.LatticeGaugeField G) (T : Finset ι) :
    tetrahedronWeight (fun _ ↦ (1 : A)) g T = 1 := by
  unfold tetrahedronWeight; split_ifs <;> rfl

/-- The middle argument `h` of `α(g, h, k)` is the link variable on the edge `[v₁, v₂]`. -/
theorem tetrahedronWeight_proj_one {H : Type*} [CommGroup H] (g : K.LatticeGaugeField H)
    (T : Finset ι) (hT : T.card = 4) :
    tetrahedronWeight (fun x : Fin 3 → H ↦ x 1) g T =
      g (T.orderEmbOfFin hT 1) (T.orderEmbOfFin hT 2) := by
  rw [tetrahedronWeight, dif_pos hT]; rfl

omit [LinearOrder ι] in
/-- A tetrahedron counted with multiplicity `-1` contributes `W(T)⁻¹`. -/
theorem tetrahedronProduct_single_neg_one {X : TopCat.{u}}
    (α : (TopCat.toSSet.obj X) _⦋3⦌ → A) (σ : ι → (TopCat.toSSet.obj X) _⦋3⦌)
    (T : ι) : TopCat.tetrahedronProduct α σ (Finsupp.single T (-1)) = (α (σ T))⁻¹ := by
  rw [TopCat.tetrahedronProduct, Finsupp.prod_single_index (zpow_zero _), zpow_neg_one]

omit [LinearOrder ι] in
/-- The empty chain has action `1`. -/
theorem tetrahedronProduct_zero {X : TopCat.{u}} (α : (TopCat.toSSet.obj X) _⦋3⦌ → A)
    (σ : ι → (TopCat.toSSet.obj X) _⦋3⦌) : TopCat.tetrahedronProduct α σ 0 = 1 :=
  Finsupp.prod_zero_index

omit [LinearOrder ι] in
/-- A single negatively oriented tetrahedron has action `W(T)⁻¹`. -/
theorem latticeAction_singleton_neg (W : Finset ι → A) (T : Finset ι) :
    latticeAction W {T} (fun _ ↦ -1) = (W T)⁻¹ := by
  simp only [latticeAction, Units.val_neg, Units.val_one, Int.reduceNeg, zpow_neg, zpow_ofNat,
    pow_one, prod_inv_distrib, prod_singleton]

omit [LinearOrder ι] in
/-- The empty triangulation has action `1`. -/
theorem latticeAction_empty (W : Finset ι → A) (ε : Finset ι → ℤˣ) :
    latticeAction W ∅ ε = 1 := by
  simp only [latticeAction, prod_empty]

/-- The trivial cochain is in symmetric gauge. -/
theorem isSymmetricGauge_one : IsSymmetricGauge (fun _ : Fin 3 → G ↦ (1 : A)) :=
  fun _ _ ↦ ⟨rfl, rfl⟩

/-- `α(g, h, k) = g h` satisfies the first condition but not `α(g, h, h⁻¹) = 1`. -/
theorem not_isSymmetricGauge_mul01 :
    ¬ IsSymmetricGauge (fun x : Fin 3 → ℤˣ ↦ x 0 * x 1) := by
  intro h
  have := (h (-1) 1).2
  revert this; decide

/-- `α(g, h, k) = h k` satisfies the second condition but not `α(g, g⁻¹, h) = 1`. -/
theorem not_isSymmetricGauge_mul12 :
    ¬ IsSymmetricGauge (fun x : Fin 3 → ℤˣ ↦ x 1 * x 2) := by
  intro h
  have := (h 1 (-1)).1
  revert this; decide

end Weights

section Inhabitants

/-- The holonomy of `hollowField` around the triangulated circle `0 → 1 → 2 → 0` is `-1`: a
flat field that is not trivial. -/
theorem curvature_hollowField : hollowField.curvature 0 1 2 = -1 := by decide

/-- `hollowField` is not the trivial field. -/
theorem hollowField_ne_one : hollowField ≠ 1 := fun h ↦ by
  have := congrArg (fun g : hollowTriangle.LatticeGaugeField ℤˣ ↦ g.toFun 0 1) h
  revert this; decide

/-- Every pure gauge field on the hollow triangle has trivial holonomy around the circle. -/
theorem curvature_gaugeTransform_one_hollow (h : Fin 3 → ℤˣ) :
    ((1 : hollowTriangle.LatticeGaugeField ℤˣ).gaugeTransform h).curvature 0 1 2 = 1 := by
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ hollowTriangle := ⟨insert_nonempty _ _, by decide⟩
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ hollowTriangle := ⟨insert_nonempty _ _, by decide⟩
  have h20 : ({2, 0} : Finset (Fin 3)) ∈ hollowTriangle := ⟨insert_nonempty _ _, by decide⟩
  simp only [LatticeGaugeField.curvature, LatticeGaugeField.gaugeTransform, if_pos h01,
    if_pos h12, if_pos h20]
  show h 0 * 1 * (h 1)⁻¹ * (h 1 * 1 * (h 2)⁻¹) * (h 2 * 1 * (h 0)⁻¹) = 1
  group

/-- The holonomy `-1` is gauge-invariant: `hollowField` is not gauge-equivalent to `1`. -/
theorem hollowField_ne_gaugeTransform_one (h : Fin 3 → ℤˣ) :
    (1 : hollowTriangle.LatticeGaugeField ℤˣ).gaugeTransform h ≠ hollowField := fun heq ↦ by
  have := curvature_gaugeTransform_one_hollow h
  rw [heq, curvature_hollowField] at this
  exact absurd this (by decide)

/-- The degenerate universal bundle of the trivial group: `EG = *`, `BG = *`. -/
def trivialBundle : UniversalPrincipalBundle Unit where
  E := Unit
  free _ _ _ := Subsingleton.elim _ _
  isNumerable := .of_paracompactSpace (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun b ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ b, fun _ ↦ (), continuous_const,
      fun _ ↦ Subsingleton.elim _ _⟩)
    ⟨fun _ ↦ (), continuous_const, fun _ ↦ Subsingleton.elim _ _⟩

/-- `BG = *` for the trivial bundle. -/
instance : Subsingleton trivialBundle.base :=
  inferInstanceAs (Subsingleton (Quotient (MulAction.orbitRel Unit Unit)))

def trivialFillings : trivialBundle.CanonicalFillings (() : trivialBundle.E) where
  path _ := ContinuousMap.const _ (Quotient.mk _ (() : trivialBundle.E))
  isHolonomy_path _ := ⟨ContinuousMap.const _ (() : trivialBundle.E), fun _ ↦ rfl, rfl,
    Subsingleton.elim (α := Unit) _ _⟩
  fill₂ _ _ := ContinuousMap.const _ (Quotient.mk _ (() : trivialBundle.E))
  fill₂_edge _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fill₃ _ _ _ := ContinuousMap.const _ (Quotient.mk _ (() : trivialBundle.E))
  fill₃_face _ _ _ :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end Inhabitants

/-- **Agreement for `TopCat.toSSet`**: an ordered tetrahedron `T = [0 < 1 < 2 < 3]` with a map
`γ : T → X` is the singular 3-simplex `σ = (TopCat.toSSetObjEquiv X _).symm γ` of `X`, whose
`i`-th face is `γ` on the ordered face of `T` omitting vertex `i`; and the weight of `T` under a
cochain `α` (`T` counted once in `TopCat.tetrahedronProduct`) is the value `α σ`.
Catalogue: qt-def-action-of-an-ordered-3-simplex-under-a-cocycle. -/
theorem toSSet_agreement {X : TopCat.{u}} {A : Type*} [CommGroup A]
    (α : (TopCat.toSSet.obj X) _⦋3⦌ → A) (γ : C(stdSimplex ℝ (Fin 4), X)) :
    (∀ i : Fin 4, X.toSSetObjEquiv _
        ((TopCat.toSSet.obj X).δ i ((X.toSSetObjEquiv (Opposite.op ⦋3⦌)).symm γ)) =
      ContinuousMap.restrictSimplex γ i.succAbove) ∧
    TopCat.tetrahedronProduct α (fun _ : Unit ↦ (X.toSSetObjEquiv (Opposite.op ⦋3⦌)).symm γ)
      (Finsupp.single () 1) = α ((X.toSSetObjEquiv (Opposite.op ⦋3⦌)).symm γ) := by
  refine ⟨fun i ↦ ContinuousMap.ext fun z ↦ rfl, ?_⟩
  rw [TopCat.tetrahedronProduct, Finsupp.prod_single_index (zpow_zero _), zpow_one]

namespace RP

open Topology

/-- The Hilbert sequence space `ℓ²(ℕ, ℝ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

theorem two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

/-- The right shift of a sequence, `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def shiftFun (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℝ) 0 (fun m _ ↦ x m) n

@[simp] theorem shiftFun_zero (x : ℕ → ℝ) : shiftFun x 0 = 0 := rfl

@[simp] theorem shiftFun_succ (x : ℕ → ℝ) (n : ℕ) : shiftFun x (n + 1) = x n := rfl

theorem memℓp_shiftFun (x : L2) : Memℓp (shiftFun x) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have hx := (memℓp_gen_iff two_toReal_pos).1 x.2
  exact (summable_nat_add_iff 1).1 (by simpa [shiftFun_succ] using hx)

/-- The right shift on `ℓ²`, a linear isometry. -/
def shift : L2 →ₗ[ℝ] L2 where
  toFun x := ⟨shiftFun x, memℓp_shiftFun x⟩
  map_add' x y := by
    ext n; change shiftFun _ n = shiftFun _ n + shiftFun _ n
    rcases n with _ | n
    · exact (add_zero 0).symm
    · exact rfl
  map_smul' c x := by
    ext n; change shiftFun _ n = c • shiftFun _ n
    cases n <;> simp [shiftFun_zero, shiftFun_succ]

theorem shift_apply_zero (x : L2) : shift x 0 = 0 := rfl

theorem shift_apply_succ (x : L2) (n : ℕ) : shift x (n + 1) = x n := rfl

theorem norm_shift (x : L2) : ‖shift x‖ = ‖x‖ := by
  have h1 := lp.norm_rpow_eq_tsum two_toReal_pos (shift x)
  have h2 := lp.norm_rpow_eq_tsum two_toReal_pos x
  have hs : Summable fun i ↦ ‖shift x i‖ ^ (2 : ENNReal).toReal :=
    (memℓp_gen_iff two_toReal_pos).1 (shift x).2
  rw [hs.tsum_eq_zero_add] at h1
  simp only [shift_apply_zero, shift_apply_succ, norm_zero] at h1
  rw [Real.zero_rpow two_toReal_pos.ne', zero_add, ← h2] at h1
  exact (Real.rpow_left_injOn two_toReal_pos.ne' |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 h1

theorem continuous_shift : Continuous shift :=
  AddMonoidHomClass.continuous_of_bound shift 1 fun x ↦ by rw [norm_shift, one_mul]

@[simp] theorem shift_apply_zero' (x : L2) : (shift x : ℕ → ℝ) 0 = 0 := rfl

@[simp] theorem shift_apply_succ' (x : L2) (n : ℕ) : (shift x : ℕ → ℝ) (n + 1) = x n := rfl

/-- The basis vector `e k` of `ℓ²`. -/
def e (k : ℕ) : L2 := lp.single 2 k (1 : ℝ)

theorem norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [e, lp.norm_single (by norm_num), norm_one]

theorem e_apply (k n : ℕ) : (e k : ℕ → ℝ) n = if n = k then 1 else 0 := by
  rw [e, lp.single_apply]
  split_ifs with h
  · subst h; exact Pi.single_eq_same _ _
  · exact Pi.single_eq_of_ne h _

theorem continuous_apply_L2 (n : ℕ) : Continuous fun x : L2 ↦ (x : ℕ → ℝ) n := by
  let f : L2 →+ ℝ :=
    { toFun x := x n, map_zero' := rfl, map_add' x y := rfl }
  exact AddMonoidHomClass.continuous_of_bound f 1 fun x ↦ by
    rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero x n

/-- The infinite sphere `S^∞`, the unit sphere of `ℓ²`. -/
abbrev Sphere : Type := Metric.sphere (0 : L2) 1

theorem norm_sphere (x : Sphere) : ‖(x : L2)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

theorem sphere_ne_zero (x : Sphere) : (x : L2) ≠ 0 := by
  intro h; have := norm_sphere x; rw [h, norm_zero] at this; exact zero_ne_one this

/-- The normalisation `v ↦ v / ‖v‖`. -/
def nrm (v : L2) : L2 := ‖v‖⁻¹ • v

theorem nrm_mem {v : L2} (hv : v ≠ 0) : nrm v ∈ Metric.sphere (0 : L2) 1 := by
  rw [mem_sphere_zero_iff_norm, nrm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem nrm_of_sphere (x : Sphere) : nrm x = x := by
  rw [nrm, norm_sphere, inv_one, one_smul]

theorem continuous_nrm {X : Type*} [TopologicalSpace X] {v : X → L2} (hv : Continuous v)
    (hne : ∀ x, v x ≠ 0) : Continuous fun x ↦ nrm (v x) :=
  (hv.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hne x)).smul hv

/-- A straight-line homotopy of maps to `S^∞`, normalised, when the segments avoid `0`. -/
theorem homotopic_of_ne_zero {X : Type*} [TopologicalSpace X] (f g : C(X, Sphere))
    (h : ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • (f x : L2) + t • (g x : L2) ≠ 0) :
    f.Homotopic g := by
  let v : unitInterval × X → L2 := fun p ↦
    (1 - (p.1 : ℝ)) • (f p.2 : L2) + (p.1 : ℝ) • (g p.2 : L2)
  have hv : Continuous v := by
    have hf : Continuous fun p : unitInterval × X ↦ (f p.2 : L2) :=
      continuous_subtype_val.comp (f.continuous.comp continuous_snd)
    have hg : Continuous fun p : unitInterval × X ↦ (g p.2 : L2) :=
      continuous_subtype_val.comp (g.continuous.comp continuous_snd)
    have ht : Continuous fun p : unitInterval × X ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul hf).add (ht.smul hg)
  have hne : ∀ p, v p ≠ 0 := fun p ↦ h p.2 p.1 p.1.2.1 p.1.2.2
  exact ⟨{ toFun := fun p ↦ ⟨nrm (v p), nrm_mem (hne p)⟩
           continuous_toFun := (continuous_nrm hv hne).subtype_mk _
           map_zero_left := fun x ↦ by
             ext1; simp only [v, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
             exact nrm_of_sphere (f x)
           map_one_left := fun x ↦ by
             ext1; simp only [v, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
             exact nrm_of_sphere (g x) }⟩

/-- The base point `e₀ ∈ S^∞`. -/
def e₀ : Sphere := ⟨e 0, by rw [mem_sphere_zero_iff_norm, norm_e]⟩

/-- The shift restricted to `S^∞`. -/
def shiftS : C(Sphere, Sphere) :=
  ⟨fun x ↦ ⟨shift x, by rw [mem_sphere_zero_iff_norm, norm_shift, norm_sphere]⟩,
    continuous_induced_rng.2 (continuous_shift.comp continuous_subtype_val)⟩

@[simp] theorem shiftS_apply (x : Sphere) : (shiftS x : L2) = shift x := rfl

theorem coord_eq {v w : L2} (h : v = w) (n : ℕ) : (v : ℕ → ℝ) n = (w : ℕ → ℝ) n := by rw [h]

theorem eq_zero_of_shift (x : L2) (t : ℝ) (ht : t < 1) (h : (1 - t) • x + t • shift x = 0) :
    x = 0 := by
  have hc : ∀ n, (1 - t) * x n + t * (shift x : ℕ → ℝ) n = 0 := fun n ↦ by
    have := coord_eq h n
    simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] using this
  have h1 : (1 - t) ≠ 0 := by linarith
  have hx : ∀ n, x n = 0 := by
    intro n
    induction n with
    | zero => simpa [h1] using hc 0
    | succ n ih => simpa [ih, h1] using hc (n + 1)
  ext n; exact hx n

/-- `S^∞` is contractible: `id ≃ shift ≃ const e₀`. -/
scoped instance : ContractibleSpace Sphere := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨e₀, ?_⟩
  refine (homotopic_of_ne_zero (ContinuousMap.id _) shiftS fun x t _ ht h ↦ ?_).trans
    (homotopic_of_ne_zero shiftS _ fun x t _ _ h ↦ ?_)
  · rcases ht.lt_or_eq with ht | rfl
    · simp only [ContinuousMap.id_apply, shiftS_apply] at h
      exact sphere_ne_zero x (eq_zero_of_shift x t ht h)
    · simp only [sub_self, zero_smul, one_smul, zero_add, shiftS_apply] at h
      have := norm_shift (x : L2)
      rw [show shift (x : L2) = 0 from h, norm_zero, norm_sphere] at this
      exact zero_ne_one this
  · have h0 := coord_eq h 0
    simp only [shiftS_apply, e₀, ContinuousMap.const_apply, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, shift_apply_zero', e_apply, if_pos,
      smul_eq_mul, mul_zero, mul_one, zero_add, lp.coeFn_zero, Pi.zero_apply] at h0
    subst h0
    simp only [sub_zero, one_smul, zero_smul, add_zero, shiftS_apply] at h
    have := norm_shift (x : L2)
    rw [h, norm_zero, norm_sphere] at this
    exact zero_ne_one this

/-- The sign `±1 ∈ ℝ` of a unit of `ℤ`. -/
def sgn (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

theorem sgn_mul (u v : ℤˣ) : sgn (u * v) = sgn u * sgn v := by simp [sgn]

theorem sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

theorem abs_sgn (u : ℤˣ) : |sgn u| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

/-- `ℤˣ = {±1}` acts on `S^∞` by `x ↦ ±x`. -/
scoped instance : MulAction ℤˣ Sphere where
  smul u x := ⟨sgn u • (x : L2), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_sgn, one_mul, norm_sphere]⟩
  one_smul x := Subtype.ext (by change sgn 1 • (x : L2) = x; simp [sgn])
  mul_smul u v x := Subtype.ext (by
    change sgn (u * v) • (x : L2) = sgn u • sgn v • (x : L2)
    rw [sgn_mul, mul_smul])

@[simp] theorem coe_smul (u : ℤˣ) (x : Sphere) : ((u • x : Sphere) : L2) = sgn u • (x : L2) :=
  rfl

scoped instance : ContinuousSMul ℤˣ Sphere :=
  ⟨continuous_prod_of_discrete_left.2 fun u ↦
    continuous_induced_rng.2 (continuous_subtype_val.const_smul (sgn u))⟩

/-- `ℝP^∞ = S^∞ / ±1`. -/
abbrev Q : Type := Quotient (MulAction.orbitRel ℤˣ Sphere)

theorem mk_eq_iff {x y : Sphere} :
    (Quotient.mk _ x : Q) = Quotient.mk _ y ↔ ∃ u : ℤˣ, u • y = x := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

theorem mk_of_coe_eq {x y : Sphere} (u : ℤˣ) (h : (x : L2) = sgn u • (y : L2)) :
    (Quotient.mk _ x : Q) = Quotient.mk _ y :=
  mk_eq_iff.2 ⟨u, Subtype.ext h.symm⟩

/-- Normalising `c • y` (`c ≠ 0`, `y ∈ S^∞`) gives `±y`. -/
theorem nrm_smul_sphere {c : ℝ} (hc : c ≠ 0) (y : Sphere) :
    ∃ u : ℤˣ, nrm (c • (y : L2)) = sgn u • (y : L2) := by
  rw [nrm, norm_smul, norm_sphere, mul_one, smul_smul, Real.norm_eq_abs]
  rcases hc.lt_or_gt with hc | hc
  · refine ⟨-1, ?_⟩
    rw [abs_of_neg hc, inv_neg, neg_mul, inv_mul_cancel₀ hc.ne]; simp [sgn]
  · refine ⟨1, ?_⟩
    rw [abs_of_pos hc, inv_mul_cancel₀ hc.ne']; simp [sgn]

theorem nrm_sgn_smul (u : ℤˣ) (v : L2) : nrm (sgn u • v) = sgn u • nrm v := by
  rw [nrm, nrm, norm_smul, Real.norm_eq_abs, abs_sgn, one_mul, smul_comm]

theorem free (u : ℤˣ) (x : Sphere) (h : u • x = x) : u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  exfalso
  have h' : -(x : L2) = x := by simpa [sgn] using congrArg Subtype.val h
  have h2 : (2 : ℝ) • (x : L2) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel _
  exact sphere_ne_zero x ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

theorem exists_localSection (b : Q) : ∃ U : Set Q, IsOpen U ∧ b ∈ U ∧
    ∃ s : U → Sphere, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  obtain ⟨n, hn⟩ : ∃ n, (x : L2) n ≠ 0 := by
    by_contra! h
    exact sphere_ne_zero x (lp.ext (funext h))
  let Φ : Q → L2 := Quotient.lift (fun y : Sphere ↦ (y : L2) n • (y : L2)) (by
    rintro y z hyz
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hyz)
    simp only [coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    linear_combination ((z : L2) n) * sgn_mul_self u)
  have hΦ : Continuous Φ := Continuous.quotient_lift
    (((continuous_apply_L2 n).comp continuous_subtype_val).smul continuous_subtype_val) _
  refine ⟨{b | Φ b ≠ 0}, isOpen_ne_fun hΦ continuous_const,
    smul_ne_zero hn (sphere_ne_zero x), fun b ↦ ⟨nrm (Φ b), nrm_mem b.2⟩,
    continuous_induced_rng.2 (continuous_nrm (hΦ.comp continuous_subtype_val) fun b ↦ b.2), ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  have hy : (y : L2) n ≠ 0 := fun h ↦ hb (by simp [Φ, h])
  obtain ⟨u, hu⟩ := nrm_smul_sphere hy y
  exact mk_of_coe_eq u hu

theorem exists_translation : ∃ τ : {p : Sphere × Sphere //
    (Quotient.mk (MulAction.orbitRel ℤˣ Sphere) p.1 : Q) = Quotient.mk _ p.2} → ℤˣ,
    Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2 := by
  let d : {p : Sphere × Sphere // (Quotient.mk _ p.1 : Q) = Quotient.mk _ p.2} → ℝ :=
    fun p ↦ ‖(p.1.1 : L2) - p.1.2‖
  have hd : Continuous d := continuous_norm.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hcases : ∀ p, (p.1.1 = p.1.2 ∧ d p = 0) ∨ (p.1.2 = (-1 : ℤˣ) • p.1.1 ∧ d p = 2) := by
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨u, hu⟩ := mk_eq_iff.1 hxy
    dsimp only at hu
    subst hu
    rcases Int.units_eq_one_or u with rfl | rfl
    · left; simp [d]
    · right
      refine ⟨by rw [smul_smul]; simp, ?_⟩
      simp only [d, coe_smul, sgn, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_smul, one_smul]
      rw [← neg_add', ← two_smul ℝ, norm_neg, norm_smul, norm_sphere]
      norm_num
  refine ⟨fun p ↦ if d p < 1 then 1 else -1, continuous_iff_continuousAt.2 fun p ↦ ?_, ?_⟩
  · refine (continuousAt_const (y := if d p < 1 then (1 : ℤˣ) else -1)).congr ?_
    by_cases h : d p < 1
    · filter_upwards [hd.continuousAt.eventually (Iio_mem_nhds h)] with q hq
      simp [h, show d q < 1 from hq]
    · have h' : 1 < d p := by rcases hcases p with h0 | h0 <;> linarith [h0.2]
      filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds h')] with q hq
      simp [h, (show 1 < d q from hq).not_gt]
  · intro p
    rcases hcases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h2, h1]
    · show (if d p < 1 then (1 : ℤˣ) else -1) • p.1.1 = p.1.2
      rw [h2, if_neg (by norm_num), h1]

/-- The vector `c₀ e₀ + c₁ e₁ + c₂ e₂ + c₃ e₃`. -/
def vec (c₀ c₁ c₂ c₃ : ℝ) : L2 := c₀ • e 0 + c₁ • e 1 + c₂ • e 2 + c₃ • e 3

@[fun_prop]
theorem Continuous.vec {X : Type*} [TopologicalSpace X] {c₀ c₁ c₂ c₃ : X → ℝ}
    (h₀ : Continuous c₀) (h₁ : Continuous c₁) (h₂ : Continuous c₂) (h₃ : Continuous c₃) :
    Continuous fun x ↦ vec (c₀ x) (c₁ x) (c₂ x) (c₃ x) :=
  (((h₀.smul continuous_const).add (h₁.smul continuous_const)).add
    (h₂.smul continuous_const)).add (h₃.smul continuous_const)

theorem vec_eq_zero {c₀ c₁ c₂ c₃ : ℝ} (h : vec c₀ c₁ c₂ c₃ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hc := fun n ↦ coord_eq h n
  simp only [vec, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    e_apply, lp.coeFn_zero, Pi.zero_apply] at hc
  exact ⟨by simpa using hc 0, by simpa using hc 1, by simpa using hc 2, by simpa using hc 3⟩

theorem smul_vec (a c₀ c₁ c₂ c₃ : ℝ) :
    a • vec c₀ c₁ c₂ c₃ = vec (a * c₀) (a * c₁) (a * c₂) (a * c₃) := by
  simp only [vec, smul_add, smul_smul]

@[fun_prop]
theorem continuous_coord {n : ℕ} (i : Fin n) : Continuous fun p : stdSimplex ℝ (Fin n) ↦ p i :=
  (continuous_apply i).comp continuous_subtype_val

theorem map_apply {m n : ℕ} (f : Fin m → Fin n) (q : stdSimplex ℝ (Fin m)) (j : Fin n) :
    stdSimplex.map f q j = ∑ i, if f i = j then q i else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- The lift of the path `u_g` (`a = ±1` the sign of `g`): `(q₀ + a q₁) e₀ + q₀ q₁ (1 - a)/2 e₁`,
the constant `e₀` for `a = 1` and a half great circle from `e₀` to `-e₀` for `a = -1`. -/
def V₂ (a : ℝ) (q : stdSimplex ℝ (Fin 2)) : L2 :=
  vec (q 0 + a * q 1) (q 0 * q 1 * ((1 - a) / 2)) 0 0

/-- The lift of the triangle `v(g, h)` (signs `1, a, b` at the vertices). -/
def V₃ (a b : ℝ) (p : stdSimplex ℝ (Fin 3)) : L2 :=
  vec (p 0 + a * p 1 + b * p 2)
    (p 0 * p 1 * ((1 - a) / 2) + p 0 * p 2 * ((1 - b) / 2) + p 1 * p 2 * ((a - b) / 2))
    (p 0 * p 1 * p 2) 0

/-- The lift of the tetrahedron `w(g, h, k)` (signs `1, a, b, c` at the vertices). -/
def V₄ (a b c : ℝ) (p : stdSimplex ℝ (Fin 4)) : L2 :=
  vec (p 0 + a * p 1 + b * p 2 + c * p 3)
    (p 0 * p 1 * ((1 - a) / 2) + p 0 * p 2 * ((1 - b) / 2) + p 0 * p 3 * ((1 - c) / 2) +
      p 1 * p 2 * ((a - b) / 2) + p 1 * p 3 * ((a - c) / 2) + p 2 * p 3 * ((b - c) / 2))
    (p 0 * p 1 * p 2 + p 0 * p 1 * p 3 + p 0 * p 2 * p 3 + a * (p 1 * p 2 * p 3))
    (p 0 * p 1 * p 2 * p 3)

theorem continuous_V₂ (a : ℝ) : Continuous (V₂ a) := by unfold V₂; fun_prop

theorem continuous_V₃ (a b : ℝ) : Continuous (V₃ a b) := by unfold V₃; fun_prop

theorem continuous_V₄ (a b c : ℝ) : Continuous (V₄ a b c) := by unfold V₄; fun_prop

theorem sgn_cases (u : ℤˣ) : sgn u = 1 ∨ sgn u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

theorem V₂_ne_zero (u : ℤˣ) (q : stdSimplex ℝ (Fin 2)) : V₂ (sgn u) q ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁, -, -⟩ := vec_eq_zero h
  have hs := stdSimplex.sum_eq_one q
  simp only [Fin.sum_univ_two] at hs
  rcases sgn_cases u with ha | ha <;> rw [ha] at h₀ h₁ <;>
    rcases eq_or_ne (q 0) 0 with z₀ | z₀ <;> rcases eq_or_ne (q 1) 0 with z₁ | z₁ <;>
    simp_all

theorem V₃_ne_zero (u v : ℤˣ) (p : stdSimplex ℝ (Fin 3)) : V₃ (sgn u) (sgn v) p ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁, h₂, -⟩ := vec_eq_zero h
  have hs := stdSimplex.sum_eq_one p
  simp only [Fin.sum_univ_three] at hs
  rcases sgn_cases u with ha | ha <;> rcases sgn_cases v with hb | hb <;> rw [ha, hb] at h₀ h₁ <;>
    rcases eq_or_ne (p 0) 0 with z₀ | z₀ <;> rcases eq_or_ne (p 1) 0 with z₁ | z₁ <;>
    rcases eq_or_ne (p 2) 0 with z₂ | z₂ <;> simp_all <;> linarith

theorem V₄_ne_zero (u v w : ℤˣ) (p : stdSimplex ℝ (Fin 4)) :
    V₄ (sgn u) (sgn v) (sgn w) p ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := vec_eq_zero h
  have hs := stdSimplex.sum_eq_one p
  simp only [Fin.sum_univ_four] at hs
  rcases sgn_cases u with ha' | ha' <;> rcases sgn_cases v with hb | hb <;>
    rcases sgn_cases w with hc | hc <;> rw [ha', hb, hc] at h₀ h₁ <;> rw [ha'] at h₂ <;>
    rcases eq_or_ne (p 0) 0 with z₀ | z₀ <;> rcases eq_or_ne (p 1) 0 with z₁ | z₁ <;>
    rcases eq_or_ne (p 2) 0 with z₂ | z₂ <;> rcases eq_or_ne (p 3) 0 with z₃ | z₃ <;>
    simp_all <;> linarith

theorem sgn_one : sgn 1 = 1 := by simp [sgn]

/-- The universal `ℤ/2`-bundle `S^∞ → ℝP^∞`: the antipodal action of `ℤˣ = {±1}` on the unit
sphere of `ℓ²`; `e₀` is the point that the fillings below use. -/
def bundle : UniversalPrincipalBundle ℤˣ where
  E := Sphere
  free := free
  isNumerable :=
    haveI := MulAction.t2Space_quotient_of_finite ℤˣ Sphere
    haveI := MulAction.paracompactSpace_quotient_of_finite ℤˣ Sphere
    .of_paracompactSpace free exists_localSection exists_translation

/-- The normalised lift `p ↦ V p / ‖V p‖` into `S^∞`. -/
def liftMap {n : ℕ} (V : stdSimplex ℝ (Fin n) → L2) (hV : Continuous V) (hne : ∀ p, V p ≠ 0) :
    C(stdSimplex ℝ (Fin n), Sphere) :=
  ⟨fun p ↦ ⟨nrm (V p), nrm_mem (hne p)⟩, continuous_induced_rng.2 (continuous_nrm hV hne)⟩

/-- The image of `liftMap` in `ℝP^∞`. -/
def baseMap {n : ℕ} (V : stdSimplex ℝ (Fin n) → L2) (hV : Continuous V) (hne : ∀ p, V p ≠ 0) :
    C(stdSimplex ℝ (Fin n), bundle.base) :=
  ⟨fun p ↦ (Quotient.mk _ (liftMap V hV hne p) : Q),
    continuous_quotient_mk'.comp (liftMap V hV hne).continuous⟩

theorem restrict_baseMap {m n : ℕ} {V : stdSimplex ℝ (Fin n) → L2} {hV : Continuous V}
    {hne : ∀ p, V p ≠ 0} {W : stdSimplex ℝ (Fin m) → L2} {hW : Continuous W}
    {hWne : ∀ p, W p ≠ 0} (f : Fin m → Fin n) (u : ℤˣ)
    (h : ∀ q, V (stdSimplex.map f q) = sgn u • W q) :
    (baseMap V hV hne).restrictSimplex f = baseMap W hW hWne := by
  ext q
  show (Quotient.mk _ (liftMap V hV hne (stdSimplex.map f q)) : Q) =
    Quotient.mk _ (liftMap W hW hWne q)
  exact mk_of_coe_eq u (by
    change nrm (V (stdSimplex.map f q)) = sgn u • nrm (W q)
    rw [h, nrm_sgn_smul])

/-- The loop `u_g` in `ℝP^∞`: the image of `V₂`, normalised. For `g = 1` it is constant at `*`;
for `g = -1` it is a half great circle from `e₀` to `-e₀` through `e₁`, closed up in `ℝP^∞`. -/
def path (g : ℤˣ) : C(stdSimplex ℝ (Fin 2), bundle.base) :=
  baseMap (V₂ (sgn g)) (continuous_V₂ _) (V₂_ne_zero g)

/-- The triangle `v(g, h)`, the normalised polynomial filling with vertex lifts
`e₀, g e₀, gh e₀`. -/
def fill₂ (g h : ℤˣ) : C(stdSimplex ℝ (Fin 3), bundle.base) :=
  baseMap (V₃ (sgn g) (sgn (g * h))) (continuous_V₃ _ _) (V₃_ne_zero g (g * h))

/-- The tetrahedron `w(g, h, k)`, with vertex lifts `e₀, g e₀, gh e₀, ghk e₀`. -/
def fill₃ (g h k : ℤˣ) : C(stdSimplex ℝ (Fin 4), bundle.base) :=
  baseMap (V₄ (sgn g) (sgn (g * h)) (sgn (g * h * k))) (continuous_V₄ _ _ _)
    (V₄_ne_zero g (g * h) (g * h * k))

theorem isHolonomy_path (g : ℤˣ) : bundle.IsHolonomy e₀ (path g) g := by
  refine ⟨liftMap (V₂ (sgn g)) (continuous_V₂ _) (V₂_ne_zero g), fun t ↦ rfl, ?_, ?_⟩
  · apply Subtype.ext
    change nrm (V₂ (sgn g) (stdSimplex.vertex 0)) = e 0
    have : V₂ (sgn g) (stdSimplex.vertex 0) = e 0 := by simp [V₂, vec]
    rw [this]; exact nrm_of_sphere e₀
  · apply Subtype.ext
    change nrm (V₂ (sgn g) (stdSimplex.vertex 1)) = sgn g • e 0
    have : V₂ (sgn g) (stdSimplex.vertex 1) = sgn g • e 0 := by simp [V₂, vec]
    rw [this, nrm_sgn_smul]; exact congrArg _ (nrm_of_sphere e₀)

theorem fill₂_edge (g h : ℤˣ) : (fill₂ g h).restrictSimplex ![0, 1] = path g ∧
    (fill₂ g h).restrictSimplex ![1, 2] = path h ∧
    (fill₂ g h).restrictSimplex ![0, 2] = path (g * h) := by
  refine ⟨restrict_baseMap _ 1 fun q ↦ ?_, restrict_baseMap _ g fun q ↦ ?_,
    restrict_baseMap _ 1 fun q ↦ ?_⟩ <;>
  · simp only [V₂, V₃, map_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, smul_vec, sgn_mul,
      sgn_one]
    simp
    try (congr 1 <;> ring)

theorem fill₃_face (g h k : ℤˣ) : (fill₃ g h k).restrictSimplex ![1, 2, 3] = fill₂ h k ∧
    (fill₃ g h k).restrictSimplex ![0, 2, 3] = fill₂ (g * h) k ∧
    (fill₃ g h k).restrictSimplex ![0, 1, 3] = fill₂ g (h * k) ∧
    (fill₃ g h k).restrictSimplex ![0, 1, 2] = fill₂ g h := by
  refine ⟨restrict_baseMap _ g fun q ↦ ?_, restrict_baseMap _ 1 fun q ↦ ?_,
    restrict_baseMap _ 1 fun q ↦ ?_, restrict_baseMap _ 1 fun q ↦ ?_⟩ <;>
  · simp only [V₃, V₄, map_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, smul_vec, sgn_mul,
      sgn_one]
    simp
    try (congr 1 <;> ring)

end RP

/-- **The canonical fillings over `S^∞ → ℝP^∞` for `G = ℤ/2 = ℤˣ`** (Dijkgraaf–Witten, p. 45),
a non-degenerate `CanonicalFillings`: `u_g` the image of a half great circle (the constant loop
for `g = 1`), `v(g, h)` and `w(g, h, k)` the normalised polynomial (affine) fillings with vertex
lifts `e₀, g e₀, gh e₀, ghk e₀` in the unit sphere of `ℓ²`.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def rpFillings_prepWitness : RP.bundle.CanonicalFillings RP.e₀ where
  path := RP.path
  isHolonomy_path := RP.isHolonomy_path
  fill₂ := RP.fill₂
  fill₂_edge := RP.fill₂_edge
  fill₃ := RP.fill₃
  fill₃_face := RP.fill₃_face

/-- Gauge-transforming the trivial field on the hollow triangle by `h = (-1, 1, 1)` puts
`h 0 * 1 * (h 1)⁻¹ = -1` on the link `{0, 1}`: the value is not that of the input field `1`,
which the identity-map fallback (or the trivial field) would give.
Catalogue: qt-def-lattice-gauge-theory. -/
theorem gaugeTransform_one_hollow_apply :
    ((1 : hollowTriangle.LatticeGaugeField ℤˣ).gaugeTransform ![-1, 1, 1]) 0 1 = -1 := by
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ hollowTriangle := ⟨insert_nonempty _ _, by decide⟩
  simp only [LatticeGaugeField.gaugeTransform, if_pos h01]
  decide

/-- The coordinate of the point `Σ pⱼ e_{vⱼ}` of the face `T` at the vertex `vⱼ` is `pⱼ`.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
theorem simplexMap_apply_orderEmbOfFin {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {T : Finset ι} (hTK : T ∈ K) {n : ℕ} (hT : T.card = n)
    (p : stdSimplex ℝ (Fin n)) (j : Fin n) :
    ((simplexMap hTK hT p).1 : ι →₀ ℝ) (T.orderEmbOfFin hT j) = p j := by
  show (∑ l, p l • Finsupp.single (T.orderEmbOfFin hT l) (1 : ℝ) : ι →₀ ℝ)
    (T.orderEmbOfFin hT j) = p j
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finsupp.single_apply, if_pos rfl, mul_one]
  · intro b _ hbj
    rw [Finsupp.single_apply, if_neg fun h ↦ hbj ((T.orderEmbOfFin hT).injective h), mul_zero]
  · intro h; exact absurd (mem_univ j) h

/-- A point `Σ pⱼ e_{vⱼ}` of the face `T` is supported on `T`.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
theorem support_simplexMap_subset {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {T : Finset ι} (hTK : T ∈ K) {n : ℕ} (hT : T.card = n)
    (p : stdSimplex ℝ (Fin n)) : (simplexMap hTK hT p).1.support ⊆ T := fun i hi ↦ by
  have hval : ((simplexMap hTK hT p).1 : ι →₀ ℝ) i =
      ∑ j, p j * Finsupp.single (T.orderEmbOfFin hT j) (1 : ℝ) i := by
    show (∑ j, p j • Finsupp.single (T.orderEmbOfFin hT j) (1 : ℝ) : ι →₀ ℝ) i = _
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finsupp.mem_support_iff, hval] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  by_contra hiT
  refine hj ?_
  rw [Finsupp.single_apply,
    if_neg fun h : T.orderEmbOfFin hT j = i ↦ hiT (h ▸ T.orderEmbOfFin_mem hT j), mul_zero]

/-- The barycentric coordinates of the point `Σ pⱼ e_{vⱼ}` of the face `T` are `p`.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
theorem bary_simplexMap {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {T : Finset ι} (hTK : T ∈ K) {n : ℕ} (hT : T.card = n)
    (p : stdSimplex ℝ (Fin n)) :
    Realization.bary T hT (simplexMap hTK hT p) (support_simplexMap_subset hTK hT p) = p := by
  ext j
  exact simplexMap_apply_orderEmbOfFin hTK hT p j

/-- The edge `{0, 1}` of the hollow triangle. -/
theorem mem_hollowTriangle_zero_one : ({0, 1} : Finset (Fin 3)) ∈ hollowTriangle :=
  ⟨insert_nonempty _ _, by decide⟩

/-- The edge `{0, 1}` has two vertices. -/
theorem card_zero_one : ({0, 1} : Finset (Fin 3)).card = 2 := by decide

/-- On the edge `{0, 1}` of the hollow triangle, the barycentric coordinates of the point
`p₀ e₀ + p₁ e₁` are `(p₀, p₁)`: `bary` is the identity of the edge, which no constant (junk)
point of `Δ¹` is.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
theorem bary_hollowTriangle_edge (p : stdSimplex ℝ (Fin 2)) :
    Realization.bary {0, 1} card_zero_one (simplexMap mem_hollowTriangle_zero_one card_zero_one p)
      (support_simplexMap_subset mem_hollowTriangle_zero_one card_zero_one p) = p :=
  bary_simplexMap _ _ p

/-- The realization `|K|` of the hollow triangle has two distinct points, the vertices `e₀` and
`e₁` (so it is neither the empty nor the one-point type).
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
theorem nontrivial_realization_hollowTriangle : Nontrivial hollowTriangle.Realization := by
  refine ⟨⟨simplexMap mem_hollowTriangle_zero_one card_zero_one (stdSimplex.vertex 0),
    simplexMap mem_hollowTriangle_zero_one card_zero_one (stdSimplex.vertex 1), fun h ↦ ?_⟩⟩
  have h0 := simplexMap_apply_orderEmbOfFin mem_hollowTriangle_zero_one card_zero_one
    (stdSimplex.vertex 0) 0
  have h1 := simplexMap_apply_orderEmbOfFin mem_hollowTriangle_zero_one card_zero_one
    (stdSimplex.vertex 1) 0
  rw [h] at h0
  have h01 := h0.symm.trans h1
  change (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 =
    (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 at h01
  simp at h01

/-- For the fillings over `S^∞ → ℝP^∞`, the canonical map on an edge labelled `-1` is the loop
`u_{-1}`, not the constant map at `*` (the fallback branch of `piece`): it has holonomy `-1`,
while the constant loop has holonomy `1`.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
theorem piece_rpFillings_two_ne_const :
    UniversalPrincipalBundle.CanonicalFillings.piece rpFillings_prepWitness 2 (fun _ _ ↦ -1) ≠
      ContinuousMap.const _ (Quotient.mk _ RP.e₀ : RP.bundle.base) := by
  intro h
  have h₁ : RP.bundle.IsHolonomy RP.e₀
      (UniversalPrincipalBundle.CanonicalFillings.piece rpFillings_prepWitness 2
        (fun _ _ ↦ -1)) (-1) :=
    rpFillings_prepWitness.isHolonomy_path (-1)
  rw [h] at h₁
  have h₂ : RP.bundle.IsHolonomy RP.e₀
      (ContinuousMap.const _ (Quotient.mk _ RP.e₀ : RP.bundle.base)) 1 :=
    ⟨ContinuousMap.const _ RP.e₀, fun _ ↦ rfl, rfl, (one_smul _ _).symm⟩
  exact absurd (isHolonomy_unique RP.bundle h₁ h₂) (by decide)

/-- On the edge `{0, 1}` of the hollow triangle, where `hollowField` is `-1`, the canonical map
of the fillings over `S^∞ → ℝP^∞` read through `onFace` is the loop `u_{-1}`, hence not the
constant map at `*`.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
theorem onFace_hollowField_edge_ne_const :
    (fun p : stdSimplex ℝ (Fin 2) ↦ UniversalPrincipalBundle.CanonicalFillings.onFace
      rpFillings_prepWitness hollowField {0, 1} card_zero_one
      (simplexMap mem_hollowTriangle_zero_one card_zero_one p)
      (support_simplexMap_subset mem_hollowTriangle_zero_one card_zero_one p)) ≠
      fun _ ↦ (Quotient.mk _ RP.e₀ : RP.bundle.base) := by
  intro h
  have hlab : hollowField (({0, 1} : Finset (Fin 3)).orderEmbOfFin card_zero_one 0)
      (({0, 1} : Finset (Fin 3)).orderEmbOfFin card_zero_one 1) = -1 := by
    have key : ∀ a b : Fin 3, a ∈ ({0, 1} : Finset (Fin 3)) → b ∈ ({0, 1} : Finset (Fin 3)) →
        a < b → hollowField a b = -1 := by decide
    exact key _ _ (orderEmbOfFin_mem _ _ 0) (orderEmbOfFin_mem _ _ 1)
      ((Finset.orderEmbOfFin _ card_zero_one).strictMono (by decide))
  refine piece_rpFillings_two_ne_const (ContinuousMap.ext fun p ↦ ?_)
  refine Eq.trans ?_ (congrFun h p)
  simp only [UniversalPrincipalBundle.CanonicalFillings.onFace, bary_simplexMap]
  show RP.path (-1) p = RP.path (hollowField (({0, 1} : Finset (Fin 3)).orderEmbOfFin
    card_zero_one 0) (({0, 1} : Finset (Fin 3)).orderEmbOfFin card_zero_one 1)) p
  rw [hlab]

end DijkgraafWittenLatticeSanity

end
end
