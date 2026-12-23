/-
Births of two copies of a closed 1-morphism.
-/
import Canon.Lemmas.Bordism.Torus.InvertibleClosed
import Canon.Lemmas.Bordism.Torus.ProductClosed
import Canon.Lemmas.Bordism.Torus.ProductComap

/-!
# The birth of two copies of a closed 1-morphism

On `B × ℝ`, `B` a product of spheres, with a structure for which this closed 1-morphism has an
invertible value in both directions of the line, the second function `u ^ 2` gives an invertible
2-morphism from nothing to two copies of `B`: the second function `u ^ 3 / 3 + u ^ 2` is, between
far levels, a slab without critical points, and cut between its two critical values it has a lower
half made of a regular piece and of the birth.

## Main definitions

* `HigherBord.Torus.AxisInvertible Z N`: the closed 1-morphism `B × ℝ` with the structure `N` has an
  invertible value, read in either direction.

## Main results

* `HigherBord.Torus.axisInvertible_of_exists`: one such 1-morphism for each direction is enough.
* `HigherBord.Torus.ClosedInvertible.axisInvertible`: from all closed 1-morphisms on `B`.
* `HigherBord.StructuredSubset.invHor_cell_restrict_of_pieces`: a 1-morphism in several pieces.
* `HigherBord.Torus.invHor_cell_line_piece`: a monotone piece is a closed cylinder.
* `HigherBord.Torus.invVert_cell_birth`: the birth.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold TensorCat
open scoped ContDiff

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The part over the box in finitely many disjoint open pieces with invertible values gives an
invertible value. -/
theorem StructuredSubset.invHor_cell_restrict_of_pieces {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts 1 0} {O : Set V} (hO : IsOpen O) (h : (N.restrict O hO).Fits f I) {m : ℕ}
    (P : Fin m → Set V) (hP : ∀ β, IsOpen (P β)) (hPO : ∀ β, P β ⊆ O)
    (hd : Pairwise (Disjoint on P))
    (hcover : ∀ v ∈ N.carrier, v ∈ O → I.InBox (f v) → ∃ β, v ∈ P β)
    (h' : ∀ β, (N.restrict (P β) (hP β)).Fits f I)
    (hinv : ∀ β, InvHor C Z ((N.restrict (P β) (hP β)).cell f hf I (h' β))) :
    InvHor C Z ((N.restrict O hO).cell f hf I h) := by
  have hd' : Pairwise (Disjoint on fun β => (N.restrict (P β) (hP β)).carrier) :=
    fun β β' hne => (hd hne).mono inter_subset_right inter_subset_right
  let φ : @Quiver.Hom SegalGamma _ m (1 : ℕ) :=
    SegalGamma.ofFun (m' := 1) fun _ => (0 : Fin 1).succ
  have hfold : ∀ β : Fin m, φ.hom.toFun β.succ = (0 : Fin 1).succ := fun β => rfl
  rw [← push_tupleCell (fun β => N.restrict (P β) (hP β)) hf h' hd' φ (N.restrict O hO) h
    (fun v hv hb => (hcover v hv.1 hv.2 hb).imp fun β hβ => ⟨hfold β, hv.1, hβ⟩)
    (fun β _ v u => ?_)]
  · refine invHor_push hC _ _ fun β => ?_
    rw [push_segalMorphism_tupleCell]
    exact hinv β
  · obtain ⟨⟨w, hw⟩, ⟨x, hx⟩, rfl, rfl, e⟩ := N.exists_total_restrict (hP β) v u
    have hwO : (v : V) ∈ O := hPO β v.2.2
    have hu : (u : V) ∈ tangentSpace (N.restrict O hO).carrier (v : V) := by
      show (u : V) ∈ tangentSpace (N.carrier ∩ O) (v : V)
      rw [tangentSpace_inter_of_isOpen hO hwO]
      exact hx
    have e' : (N.restrict O hO).total ⟨(v : V), hw, hwO⟩ ⟨(u : V), hu⟩ =
        N.total ⟨(v : V), hw⟩ ⟨(u : V), hx⟩ :=
      N.total_restrict hO (v := ⟨(v : V), hw, hwO⟩) (u := ⟨(u : V), hu⟩)
        (u' := ⟨(u : V), hx⟩) rfl
    exact ⟨⟨(v : V), hw, hwO⟩, ⟨(u : V), hu⟩, rfl, rfl, e'.trans e⟩

namespace Torus

variable {ι : Type} [Fintype ι] {a : ι → ℕ}

/-- A constant first function and a function of the line. -/
def axisFun (c₀ : ℝ) (τ : ℝ → ℝ) (v : LineSpace a) : Fin (1 + 1) → ℝ := ![c₀, τ v.2]

/-- The functions are smooth. -/
theorem contDiff_axisFun {c₀ : ℝ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (axisFun (a := a) c₀ τ) :=
  contDiff_pair contDiff_const (hτ.comp contDiff_snd)

variable {p q : ℕ}

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- **A homotopy of functions of the line fits** when the parts over the boxes stay in one
compact set, the first functions stay between the intervals and the levels are regular. -/
theorem fitsHomotopy_axis (N : StructuredSubset F E n (LineSpace a)) {O : Set ℝ} (hO : IsOpen O)
    (hN : N.carrier = sphereProd a ×ˢ O) {s : LineSpace a × ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {I₀ I₁ : Cuts p q} {K : Set ℝ} (hK : IsCompact K)
    (hKO : K ⊆ O)
    (hbox : ∀ r : Icc (0 : ℝ) 1, ∀ u ∈ O, (Cuts.lerp I₀ I₁ r).left 1 0 < τ (u, r) →
      τ (u, r) < (Cuts.lerp I₀ I₁ r).right 1 (Fin.last _) → u ∈ K)
    (hbetween : ∀ r : Icc (0 : ℝ) 1, ∀ v ∈ N.carrier, v.2 ∈ K → ∀ j,
      ¬((Cuts.lerp I₀ I₁ r).left 0 j ≤ s (v, r) ∧ s (v, r) ≤ (Cuts.lerp I₀ I₁ r).right 0 j))
    (hreg : ∀ r : Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ K, (Cuts.lerp I₀ I₁ r).left 1 j ≤ τ (u, r) →
      τ (u, r) ≤ (Cuts.lerp I₀ I₁ r).right 1 j → deriv (fun x => τ (x, r)) u ≠ 0) :
    N.FitsHomotopy (fun z => ![s z, τ (z.1.2, z.2)]) I₀ I₁ := by
  refine ⟨⟨sphereProd a ×ˢ K, fun v hv => hN ▸ ⟨hv.1, hKO hv.2⟩,
    (isCompact_sphereProd _).prod hK, fun r v hv hb => ?_⟩, fun r => ?_⟩
  · have hv' : v ∈ sphereProd a ×ˢ O := hN ▸ hv
    exact ⟨hv'.1, hbox r _ hv'.2 (hb 1).1 (hb 1).2⟩
  have ht : ContDiff ℝ ∞ fun v : LineSpace a => τ (v.2, r) :=
    hτ.comp (contDiff_snd.prodMk contDiff_const)
  have hτr : ContDiff ℝ ∞ fun x : ℝ => τ (x, r) := hτ.comp (contDiff_id.prodMk contDiff_const)
  refine N.transversal_pair (hs.comp (contDiff_id.prodMk contDiff_const)) ht
    (fun j v hv hb hj => absurd hj ?_) fun j v hv hb hj => ?_
  · have hv' : v ∈ sphereProd a ×ˢ O := hN ▸ hv
    exact hbetween r v hv (hbox r _ hv'.2 (hb 1).1 (hb 1).2) j
  · have hv' : v ∈ sphereProd a ×ˢ O := hN ▸ hv
    refine ⟨(0, 1), ?_, ?_⟩
    · have e : N.carrier = (sphereProd a ×ˢ univ) ∩ Prod.snd ⁻¹' O := by
        rw [hN]; ext w; simp
      rw [e, tangentSpace_inter_of_isOpen (U := Prod.snd ⁻¹' O) (hO.preimage continuous_snd) hv'.2]
      exact (mem_tangentSpace_sphereProd hv'.1).2 fun k => Finset.sum_eq_zero fun _ _ => mul_zero _
    · have h := (hτr.differentiable (by simp) v.2).hasDerivAt.comp_hasFDerivAt v
        (hasFDerivAt_snd (𝕜 := ℝ) (E := (i : ι) → Fin (a i + 1) → ℝ) (F := ℝ) (p := v))
      rw [show (fun x : LineSpace a => τ (x.2, r)) = (fun x => τ (x, r)) ∘ Prod.snd from rfl,
        h.fderiv]
      simpa using hreg r j v.2 (hbox r _ hv'.2 (hb 1).1 (hb 1).2) hj.1 hj.2

/-- An affine function of the line. -/
def affineFun (m e u : ℝ) : ℝ := m * u + e

/-- Affine functions are smooth. -/
theorem contDiff_affineFun {m e : ℝ} : ContDiff ℝ ∞ (affineFun m e) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

/-- Two products of numbers of the same sign stay positive along straight paths. -/
theorem lerp_mul_lerp_pos {m m' x x' p : ℝ} (hm : 0 < m * m') (hx : 0 < m * x)
    (hx' : 0 < m' * x') (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < ((1 - p) * m + p * m') * ((1 - p) * x + p * x') := by
  have key : ∀ {y y' : ℝ}, 0 < y → 0 < y' → 0 < (1 - p) * y + p * y' := fun h h' => by
    simpa using lerp_lt_lerp hp.1 hp.2 h h'
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hm.ne') with h | h
  · have h' := neg_of_mul_pos_right hm h.le
    have h1 := key (neg_pos.2 h) (neg_pos.2 h')
    have h2 := key (neg_pos.2 (neg_of_mul_pos_right hx h.le))
      (neg_pos.2 (neg_of_mul_pos_right hx' h'.le))
    nlinarith [mul_pos h1 h2]
  · have h' := (pos_iff_pos_of_mul_pos hm).1 h
    exact mul_pos (key h h')
      (key ((pos_iff_pos_of_mul_pos hx).1 h) ((pos_iff_pos_of_mul_pos hx').1 h'))

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- **Paths of affine functions fit**: the slopes have one sign and the first functions lie between
the intervals. -/
theorem fitsHomotopy_affine (N : StructuredSubset F E n (LineSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {s s' : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs' : ContDiff ℝ ∞ s') {m m' e e' : ℝ} (hm : 0 < m * m') {I I' : Cuts 1 0}
    (hI : Between s I) (hI' : Between s' I') :
    N.FitsHomotopy (fun z => ![(1 - z.2) * s z.1 + z.2 * s' z.1,
      affineFun ((1 - z.2) * m + z.2 * m') ((1 - z.2) * e + z.2 * e') z.1.2]) I I' := by
  have hne : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * m + r * m' ≠ 0 := fun r hr =>
    left_ne_zero_of_mul (lerp_mul_lerp_pos hm (mul_self_pos.2 (left_ne_zero_of_mul hm.ne'))
      (mul_self_pos.2 (right_ne_zero_of_mul hm.ne')) hr).ne'
  let A := min (I.left 1 0) (I'.left 1 0)
  let B := max (I.right 1 0) (I'.right 1 0)
  have hcont : ∀ c d : ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.2) * c + z.2 * d := fun c d =>
    ((contDiff_const.sub contDiff_snd).mul contDiff_const).add (contDiff_snd.mul contDiff_const)
  refine fitsHomotopy_axis N isOpen_univ hN
    (s := fun z => (1 - z.2) * s z.1 + z.2 * s' z.1)
    (((contDiff_const.sub contDiff_snd).mul (hs.comp contDiff_fst)).add
      (contDiff_snd.mul (hs'.comp contDiff_fst)))
    (τ := fun z => affineFun ((1 - z.2) * m + z.2 * m') ((1 - z.2) * e + z.2 * e') z.1)
    (((hcont m m').mul contDiff_fst).add (hcont e e'))
    (K := (fun z : ℝ × ℝ => (z.1 - ((1 - z.2) * e + z.2 * e')) / ((1 - z.2) * m + z.2 * m')) ''
      (Icc A B ×ˢ Icc 0 1))
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((continuous_fst.sub (hcont e e').continuous).continuousOn.div
        (hcont m m').continuous.continuousOn fun z hz => hne z.2 hz.2)) (subset_univ _)
    (fun r u _ h₁ h₂ => ?_) (fun r v hv _ j hj => ?_) fun r j u _ _ _ h0 => ?_
  · refine ⟨(affineFun ((1 - r.1) * m + r.1 * m') ((1 - r.1) * e + r.1 * e') u, r.1),
      ⟨⟨?_, ?_⟩, r.2⟩, ?_⟩
    · refine le_trans ?_ h₁.le
      change A ≤ (1 - r.1) * I.left 1 0 + r.1 * I'.left 1 0
      nlinarith [min_le_left (I.left 1 0) (I'.left 1 0), min_le_right (I.left 1 0) (I'.left 1 0),
        r.2.1, r.2.2]
    · refine h₂.le.trans ?_
      change (1 - r.1) * I.right 1 0 + r.1 * I'.right 1 0 ≤ B
      nlinarith [le_max_left (I.right 1 0) (I'.right 1 0),
        le_max_right (I.right 1 0) (I'.right 1 0), r.2.1, r.2.2]
    · show (affineFun _ _ u - _) / _ = u
      rw [affineFun, add_sub_cancel_right, mul_div_cancel_left₀ _ (hne r r.2)]
  · obtain ⟨h₁, h₂⟩ := hI v (hN ▸ hv)
    obtain ⟨h₁', h₂'⟩ := hI' v (hN ▸ hv)
    revert j
    refine Fin.forall_fin_two.2 ⟨fun hj => ?_, fun hj => ?_⟩
    · exact absurd hj.2 (not_le.2 (lerp_lt_lerp r.2.1 r.2.2 h₁ h₁'))
    · exact absurd hj.1 (not_le.2 (lerp_lt_lerp r.2.1 r.2.2 h₂ h₂'))
  · exact hne r r.2 (Eq.trans (by simp [affineFun]) h0)

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- Affine functions that are not constant fit. -/
theorem fits_affine (N : StructuredSubset F E n (LineSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {s : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s) {m e : ℝ}
    (hm : m ≠ 0) {I : Cuts 1 0} (hI : Between s I) :
    N.Fits (fun v => ![s v, affineFun m e v.2]) I := by
  have h := (fitsHomotopy_affine N hN hs hs (e := e) (e' := e) (mul_self_pos.2 hm) hI hI).left
  rwa [show (fun v : LineSpace a => _) = fun v => ![s v, affineFun m e v.2] from
    funext fun v => by simp] at h

/-- **Independence of the affine function**, up to its direction, and of the first function. -/
theorem piZero_mk_cell_affine_eq (N : StructuredSubset F E n (LineSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) {s s' : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs' : ContDiff ℝ ∞ s') {m m' e e' : ℝ} (hm : 0 < m * m') {I I' : Cuts 1 0}
    (hI : Between s I) (hI' : Between s' I') (h : N.Fits (fun v => ![s v, affineFun m e v.2]) I)
    (h' : N.Fits (fun v => ![s' v, affineFun m' e' v.2]) I') :
    SSet.π₀.mk (N.cell _ (contDiff_pair hs (contDiff_affineFun.comp contDiff_snd)) I h) =
      SSet.π₀.mk (N.cell _ (contDiff_pair hs' (contDiff_affineFun.comp contDiff_snd)) I' h') := by
  have e₀ := N.piZero_mk_cell_eq_of_homotopy (contDiff_pair
    (((contDiff_const.sub contDiff_snd).mul (hs.comp contDiff_fst)).add
      (contDiff_snd.mul (hs'.comp contDiff_fst)))
    (((((contDiff_const.sub contDiff_snd).mul contDiff_const).add
      (contDiff_snd.mul contDiff_const)).mul (contDiff_snd.comp contDiff_fst)).add
        (((contDiff_const.sub contDiff_snd).mul contDiff_const).add
          (contDiff_snd.mul contDiff_const))))
    (fitsHomotopy_affine N hN hs hs' (e := e) (e' := e') hm hI hI')
  exact ((congrArg SSet.π₀.mk (N.cell_congr h _ (funext fun v => by simp [affineFun])
    rfl)).trans e₀).trans (congrArg SSet.π₀.mk (N.cell_congr _ h'
      (funext fun v => by simp [affineFun]) rfl))

/-- The product `B × ℝ` with the structure `N` is, read in either direction of the line, a closed
1-morphism with an invertible value. -/
def AxisInvertible (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj)
    (N : StructuredSubset F E n (LineSpace a)) : Prop :=
  ∀ (s : LineSpace a → ℝ) (hs : ContDiff ℝ ∞ s) (m e : ℝ) (I : Cuts 1 0)
    (h : N.Fits (fun v => ![s v, affineFun m e v.2]) I), m ≠ 0 → Between s I →
      InvHor C Z (N.cell _ (contDiff_pair hs (contDiff_affineFun.comp contDiff_snd)) I h)

/-- One closed 1-morphism for each of the two directions of the line is enough. -/
theorem axisInvertible_of_exists (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n (LineSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (H : ∀ σ : ℝ, σ ≠ 0 → ∃ (s : LineSpace a → ℝ) (hs : ContDiff ℝ ∞ s) (m e : ℝ) (I : Cuts 1 0)
      (h : N.Fits (fun v => ![s v, affineFun m e v.2]) I), 0 < σ * m ∧ Between s I ∧
          InvHor C Z (N.cell _ (contDiff_pair hs (contDiff_affineFun.comp contDiff_snd)) I h)) :
    AxisInvertible Z N := fun s hs m e I h hm hI => by
  obtain ⟨s', hs', m', e', I', h', hm', hI', key⟩ := H m hm
  exact (invHor_congr hC (piZero_mk_cell_affine_eq N hN hs hs' hm' hI hI' h h')).2 key

/-- **A monotone piece is a closed cylinder.**  Over an interval at whose ends the function of
the line is on opposite sides of the interval of levels and in which its derivative keeps the
direction, the 1-morphism has an invertible value. -/
theorem invHor_cell_line_piece (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n (LineSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (hP : AxisInvertible Z N)
    {c₀ : ℝ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {I : Cuts 1 0} (hc₀ : I.right 0 0 < c₀)
    (hc₁ : c₀ < I.left 0 (1 : Fin 2)) {α β σ : ℝ} (hαβ : α < β) (hσ : σ ≠ 0)
    (hlo : σ * τ α < min (σ * I.left 1 0) (σ * I.right 1 0))
    (hhi : max (σ * I.left 1 0) (σ * I.right 1 0) < σ * τ β)
    (hd : ∀ u ∈ Ioo α β, 0 < σ * deriv τ u)
    (h : (N.restrict (Prod.snd ⁻¹' Ioo α β) (isOpen_Ioo.preimage continuous_snd)).Fits
      (axisFun c₀ τ) I) :
    InvHor C Z ((N.restrict (Prod.snd ⁻¹' Ioo α β) (isOpen_Ioo.preimage continuous_snd)).cell
      (axisFun c₀ τ) (contDiff_axisFun hτ) I h) := by
  set O : Set (LineSpace a) := Prod.snd ⁻¹' Ioo α β
  have hO : IsOpen O := isOpen_Ioo.preimage continuous_snd
  let m := (τ β - τ α) / (β - α)
  have hlt : σ * τ α < σ * τ β :=
    lt_of_lt_of_le hlo ((min_le_left _ _).trans (le_max_left _ _)) |>.trans hhi
  have hm : 0 < σ * m := by
    have : σ * m = (σ * τ β - σ * τ α) / (β - α) := by simp [m]; ring
    rw [this]
    exact div_pos (sub_pos.2 hlt) (sub_pos.2 hαβ)
  let ℓ : ℝ → ℝ := affineFun m (τ α - m * α)
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_affineFun
  let T : ℝ × ℝ → ℝ := fun z => (1 - z.2) * τ z.1 + z.2 * ℓ z.1
  have hT : ContDiff ℝ ∞ T := ((contDiff_const.sub contDiff_snd).mul (hτ.comp contDiff_fst)).add
    (contDiff_snd.mul (hℓ.comp contDiff_fst))
  have hℓd : ∀ u, deriv ℓ u = m := fun u => by
    show deriv (fun x => m * x + (τ α - m * α)) u = m
    simp
  have hTd : ∀ (r : ℝ) u, deriv (fun x => T (x, r)) u = (1 - r) * deriv τ u + r * m := fun r u =>
    ((((hτ.differentiable (by simp) u).hasDerivAt.const_mul (1 - r)).add
      (((hℓ.differentiable (by simp) u).hasDerivAt.const_mul r))).congr_deriv (by rw [hℓd])).deriv
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo α β, 0 < σ * deriv (fun x => T (x, r)) u :=
    fun r hr u hu => by
      rw [hTd]
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]; simpa using hd u hu
      · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (hd u hu).le, mul_pos h0 hm]
  have hTe : ∀ r, T (α, r) = τ α ∧ T (β, r) = τ β := fun r => by
    have : m * (β - α) = τ β - τ α := div_mul_cancel₀ _ (sub_ne_zero.2 hαβ.ne')
    constructor
    · simp [T, ℓ, affineFun]; ring
    · simp only [T, ℓ, affineFun]
      linear_combination r * this
  -- levels stay in a compact part of the interval
  obtain ⟨l, hl⟩ : ∃ l, l = I.left 1 0 := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = I.right 1 0 := ⟨_, rfl⟩
  let B : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => σ * T z) ⁻¹'
    Icc (min (σ * l) (σ * r₁)) (max (σ * l) (σ * r₁)) ∩ Icc α β ×ˢ Icc 0 1
  have hB : IsCompact B := (isCompact_Icc.prod isCompact_Icc).inter_left
    (isClosed_Icc.preimage ((continuous_const.mul hT.continuous)))
  have hBO : Prod.fst '' B ⊆ Ioo α β := by
    rintro _ ⟨⟨u, r⟩, ⟨⟨h₁, h₂⟩, hu, hr⟩, rfl⟩
    refine ⟨hu.1.lt_of_ne fun e => ?_, hu.2.lt_of_ne fun e => ?_⟩
    · subst e
      simp only [(hTe r).1, hl, hr₁] at h₁ h₂
      exact absurd h₁ (not_le.2 hlo)
    · obtain rfl : u = β := e
      simp only [(hTe r).2, hl, hr₁] at h₁ h₂
      exact absurd h₂ (not_le.2 hhi)
  have hmem : ∀ {r u : ℝ}, r ∈ Icc (0 : ℝ) 1 → u ∈ Icc α β → l ≤ T (u, r) → T (u, r) ≤ r₁ →
      u ∈ Prod.fst '' B := fun {r u} hr hu h₁ h₂ => by
    refine ⟨(u, r), ⟨?_, hu, hr⟩, rfl⟩
    rcases le_total 0 σ with hs | hs
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₁ hs),
        (mul_le_mul_of_nonneg_left h₂ hs).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₂ hs),
        (mul_le_mul_of_nonpos_left h₁ hs).trans (le_max_left _ _)⟩
  have hNO : (N.restrict O hO).carrier = sphereProd a ×ˢ Ioo α β := by
    show N.carrier ∩ O = _
    rw [hN]; ext w; simp [O]
  have hh : (N.restrict O hO).FitsHomotopy (fun z => ![c₀, T (z.1.2, z.2)]) I I := by
    refine fitsHomotopy_axis (N.restrict O hO) isOpen_Ioo hNO (s := fun _ => c₀) contDiff_const hT
      (hB.image continuous_fst) hBO (fun r u hu h₁ h₂ => ?_) (fun r v _ _ j hj => ?_)
      (fun r j u hu _ _ e => ?_)
    · rw [Cuts.lerp_self] at h₁ h₂
      exact hmem r.2 (Ioo_subset_Icc_self hu) (hl.le.trans h₁.le) (h₂.le.trans hr₁.ge)
    · rw [Cuts.lerp_self] at hj
      revert j
      exact Fin.forall_fin_two.2 ⟨fun hj => absurd hj.2 (not_le.2 hc₀),
        fun hj => absurd hj.1 (not_le.2 hc₁)⟩
    · have := hpos r r.2 u (hBO hu)
      rw [e, mul_zero] at this
      exact lt_irrefl _ this
  have e := (N.restrict O hO).piZero_mk_cell_eq_of_homotopy
    (contDiff_pair contDiff_const (hT.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
    hh
  have e₀ : (fun v : LineSpace a => ![c₀, T (v.2, 0)]) = axisFun c₀ τ := by
    funext v; simp [axisFun, T]
  have e₁ : (fun v : LineSpace a => ![c₀, T (v.2, 1)]) = axisFun c₀ ℓ := by
    funext v; simp [axisFun, T]
  have hfℓ : (N.restrict O hO).Fits (axisFun c₀ ℓ) I := e₁ ▸ hh.right
  refine (invHor_congr hC ((congrArg SSet.π₀.mk ((N.restrict O hO).cell_congr h hh.left e₀.symm
    rfl)).trans (e.trans (congrArg SSet.π₀.mk
        ((N.restrict O hO).cell_congr (hf' := contDiff_axisFun hℓ) hh.right hfℓ e₁
    rfl))))).2 ?_
  -- the affine piece is the whole line
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hm.ne'
  have hfull : ∀ v ∈ N.carrier, I.InBox (axisFun c₀ ℓ v) → v.2 ∈ Ioo α β := fun v _ hb => by
    have h₁ : I.left 1 0 < ℓ v.2 ∧ ℓ v.2 < I.right 1 0 := hb 1
    have hb₁ : σ * τ α < σ * ℓ v.2 ∧ σ * ℓ v.2 < σ * τ β := by
      rcases lt_or_gt_of_ne hσ with hs | hs
      · exact ⟨hlo.trans_le (min_le_right _ _) |>.trans (mul_lt_mul_of_neg_left h₁.2 hs),
          (mul_lt_mul_of_neg_left h₁.1 hs).trans_le (le_max_left _ _) |>.trans hhi⟩
      · exact ⟨hlo.trans_le (min_le_left _ _) |>.trans (mul_lt_mul_of_pos_left h₁.1 hs),
          (mul_lt_mul_of_pos_left h₁.2 hs).trans_le (le_max_right _ _) |>.trans hhi⟩
    have hmb : m * (β - α) = τ β - τ α := div_mul_cancel₀ _ (sub_ne_zero.2 hαβ.ne')
    have hmb' : σ * (m * (β - α)) = σ * τ β - σ * τ α := by rw [hmb]; ring
    simp only [ℓ, affineFun, mul_add, mul_sub] at hb₁
    constructor
    · by_contra hv
      nlinarith [hb₁.1, mul_nonneg hm.le (sub_nonneg.2 (not_lt.1 hv))]
    · by_contra hv
      nlinarith [hb₁.2, hmb', mul_nonneg hm.le (sub_nonneg.2 (not_lt.1 hv))]
  have hb : Between (fun _ : LineSpace a => c₀) I := fun _ _ => ⟨hc₀, hc₁⟩
  rw [N.cell_restrict (contDiff_axisFun hℓ) hO (fits_affine N hN contDiff_const hm0 hb) hfℓ hfull]
  exact hP _ contDiff_const _ _ _ _ hm0 hb

/-- The products of spheres with invertible closed 1-morphisms for every structure. -/
theorem ClosedInvertible.axisInvertible (hC : IsSymmetricMonoidalComplete C)
    (hP : ClosedInvertible Z a) (N : StructuredSubset F E n (LineSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) : AxisInvertible Z N := by
  intro s hs m e I h hm hI
  let ℓ' : LineSpace a → LineSpace a := fun w => (w.1, (w.2 - e) / m)
  have hℓ' : ContDiff ℝ ∞ ℓ' := contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const m)
  let g : LineSpace a → LineSpace a := fun w => (w.1, affineFun m e w.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_affineFun.comp contDiff_snd)
  have hgg' : ∀ w, g (ℓ' w) = w := fun w => Prod.ext rfl (by
    simp only [g, affineFun, ℓ']; field_simp; ring)
  have hg'g : ∀ w, ℓ' (g w) = w := fun w => Prod.ext rfl (by
    simp only [g, affineFun, ℓ']; field_simp; ring)
  have hmaps : ∀ w ∈ sphereProd a ×ˢ (univ : Set ℝ), ℓ' w ∈ N.carrier := fun w hw => by
    rw [hN]; exact ⟨hw.1, mem_univ _⟩
  have hS : IsSubmanifold n (sphereProd a ×ˢ (univ : Set ℝ)) := hN ▸ N.isSubmanifold
  let N' := N.comap hS (g := ℓ') (L := fderiv ℝ ℓ') hmaps
    (fun w hw u hu => fderiv_mem_tangentSpace_of_mapsTo hS hw (hℓ'.differentiable (by simp) _)
      hmaps hu)
    (fun w hw u hu h0 => by
      have := fderiv_fderiv_eq_self hS hw (h := g) (hℓ'.differentiable (by simp) _)
        (hg.differentiable (by simp) _) (fun w _ => hgg' w) hu
      rw [← this, h0, map_zero])
    hℓ'.continuous.continuousOn (hℓ'.continuous_fderiv (by simp)).continuousOn
  have hb : Between (fun w => s (ℓ' w)) I := fun w hw => hI _ ⟨hw.1, mem_univ _⟩
  have hN' : N'.Fits (lineFun fun w => s (ℓ' w)) I := hb.fits N' rfl (hs.comp hℓ')
  refine (invHor_congr hC (N'.piZero_mk_cell_eq_of_transport N hℓ' hg hmaps
    (fun w hw => ⟨(hN ▸ hw : w ∈ _ ×ˢ _).1, mem_univ _⟩)
    (fun w _ => hgg' w) (fun w _ => hg'g w) (fun w u u' hu' => N.total_congr rfl hu')
    (contDiff_lineFun (hs.comp hℓ')) (contDiff_pair hs (contDiff_affineFun.comp contDiff_snd))
      (fun w _ => ?_) hN')).1 (hP N' rfl _ (hs.comp hℓ') I hb)
  show ![s (ℓ' w), affineFun m e (ℓ' w).2] = ![s (ℓ' w), w.2]
  rw [show affineFun m e (ℓ' w).2 = w.2 from congrArg Prod.snd (hgg' w)]

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- A constant first function between the intervals and regular levels in a compact part fit. -/
theorem fits_axis (N : StructuredSubset F E n (LineSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ)
    {O : Set ℝ} (hO : IsOpen O) {c₀ : ℝ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {I : Cuts p q}
    (hc : ∀ j, ¬(I.left 0 j ≤ c₀ ∧ c₀ ≤ I.right 0 j)) {K : Set ℝ} (hK : IsCompact K) (hKO : K ⊆ O)
    (hbox : ∀ u ∈ O, I.left 1 0 < τ u → τ u < I.right 1 (Fin.last _) → u ∈ K)
    (hreg : ∀ j, ∀ u ∈ K, I.left 1 j ≤ τ u → τ u ≤ I.right 1 j → deriv τ u ≠ 0) :
    (N.restrict (Prod.snd ⁻¹' O) (hO.preimage continuous_snd)).Fits (axisFun c₀ τ) I := by
  refine (fitsHomotopy_axis (N.restrict (Prod.snd ⁻¹' O) (hO.preimage continuous_snd)) hO ?_
    (s := fun _ => c₀) contDiff_const (τ := fun z => τ z.1) (hτ.comp contDiff_fst) hK hKO
    (I₀ := I) (I₁ := I) ?_ ?_ ?_).left
  · show N.carrier ∩ Prod.snd ⁻¹' O = _
    rw [hN]; ext w; simp
  all_goals intro r; rw [Cuts.lerp_self]
  exacts [hbox, fun _ _ _ => hc, hreg]

/-- The function with one maximum and one minimum. -/
def snake (u : ℝ) : ℝ := u ^ 3 / 3 + u ^ 2

/-- The function is smooth. -/
theorem contDiff_snake : ContDiff ℝ ∞ snake :=
  ((contDiff_id.pow 3).div_const 3).add (contDiff_id.pow 2)

/-- The derivative of the function. -/
theorem deriv_snake (u : ℝ) : deriv snake u = u * (u + 2) := by
  refine ((((hasDerivAt_id u).fun_pow 3).div_const 3).add ((hasDerivAt_id u).fun_pow 2)
    |>.congr_deriv ?_).deriv
  simp
  ring

/-- The critical values are `0` and `4 / 3`. -/
theorem snake_of_deriv_eq_zero {u : ℝ} (h : deriv snake u = 0) :
    snake u = 0 ∨ snake u = 4 / 3 := by
  rw [deriv_snake, mul_eq_zero] at h
  rcases h with h | h
  · left; simp [snake, h]
  · right; obtain rfl : u = -2 := by linarith
    norm_num [snake]

/-- Points of bounded value are bounded. -/
theorem snake_mem_Icc {u : ℝ} (h₁ : -6 ≤ snake u) (h₂ : snake u ≤ 6) : u ∈ Icc (-6) 6 := by
  simp only [snake] at h₁ h₂
  constructor <;> by_contra h <;> rw [not_le] at h
  · nlinarith [mul_pos (neg_pos.2 (show u + 6 < 0 by linarith))
        (sq_pos_of_ne_zero (show u ≠ 0 by linarith))]
  · nlinarith [mul_pos (sub_pos.2 h) (sq_pos_of_ne_zero (show u ≠ 0 by linarith))]

/-- The cuts of the function: below, between and above the critical values. -/
def snakeCuts (J : IntSimplex 1 0) : Cuts 1 2 :=
  Cuts.mk J (IntSimplex.ofEnds ![-6, 1 / 2, 5] ![-5, 5 / 6, 6]
    (by intro j; fin_cases j <;> norm_num)
    (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
      ⟨show (-6 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) ≤ 5 by norm_num⟩))
    (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
      ⟨show (-5 : ℝ) ≤ 5 / 6 by norm_num, show (5 / 6 : ℝ) ≤ 6 by norm_num⟩)))

/-- The cuts round the minimum. -/
def birthCuts (J : IntSimplex 1 0) : Cuts 1 1 :=
  (snakeCuts J).select (𝟙 _) (SimplexCategory.δ 2)

variable (N : StructuredSubset F E n (LineSpace a)) {c₀ : ℝ}

/-- The levels of the function on the two sides of `-3/2` are invertible 1-morphisms. -/
theorem invHor_cell_snake_side (hC : IsSymmetricMonoidalComplete C) (hP : AxisInvertible Z N)
    (hN : N.carrier = sphereProd a ×ˢ univ) {I : Cuts 1 0} (hc₀ : I.right 0 0 < c₀)
    (hc₁ : c₀ < I.left 0 (1 : Fin 2))
    (hI : (I.left 1 0 = -6 ∧ I.right 1 0 = -5) ∨ (I.left 1 0 = 1 / 2 ∧ I.right 1 0 = 5 / 6))
    {O : Set ℝ} (hO : IsOpen O) (hO' : O = Iio (-3 / 2) ∨ O = Ioi (-3 / 2))
    (h : (N.restrict (Prod.snd ⁻¹' O) (hO.preimage continuous_snd)).Fits (axisFun c₀ snake) I) :
    InvHor C Z ((N.restrict (Prod.snd ⁻¹' O) (hO.preimage continuous_snd)).cell
      (axisFun c₀ snake) (contDiff_axisFun contDiff_snake) I h) := by
  have hc : ∀ j, ¬(I.left 0 j ≤ c₀ ∧ c₀ ≤ I.right 0 j) :=
    Fin.forall_fin_two.2 ⟨fun h => absurd h.2 (not_le.2 hc₀), fun h => absurd h.1 (not_le.2 hc₁)⟩
  have hcrit : ∀ u, I.left 1 0 ≤ snake u → snake u ≤ I.right 1 0 → deriv snake u ≠ 0 := by
    intro u h₁ h₂ hd
    rcases hI with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases snake_of_deriv_eq_zero hd with e | e <;>
      rw [e₁, e] at h₁ <;> rw [e₂, e] at h₂ <;> linarith
  -- one piece
  have piece : ∀ (α β σ : ℝ), α < β → σ ≠ 0 →
      σ * snake α < min (σ * I.left 1 0) (σ * I.right 1 0) →
      max (σ * I.left 1 0) (σ * I.right 1 0) < σ * snake β →
      (∀ u ∈ Ioo α β, 0 < σ * (u * (u + 2))) →
      ∃ h' : (N.restrict (Prod.snd ⁻¹' Ioo α β) (isOpen_Ioo.preimage continuous_snd)).Fits
          (axisFun c₀ snake) I,
        InvHor C Z ((N.restrict (Prod.snd ⁻¹' Ioo α β) (isOpen_Ioo.preimage continuous_snd)).cell
          (axisFun c₀ snake) (contDiff_axisFun contDiff_snake) I h') := by
    intro α β σ hαβ hσ hlo hhi hd
    have hf := fits_axis N hN (O := Ioo α β) isOpen_Ioo (c₀ := c₀) contDiff_snake (I := I) hc
      (K := Icc α β ∩ snake ⁻¹' Icc (I.left 1 0) (I.right 1 0))
      (isCompact_Icc.inter_right (isClosed_Icc.preimage contDiff_snake.continuous))
      (fun u hu => by
        refine ⟨hu.1.1.lt_of_ne fun e => ?_, hu.1.2.lt_of_ne fun e => ?_⟩
        · subst e
          rcases le_total 0 σ with hs | hs
          · nlinarith [hu.2.1, hlo.trans_le (min_le_left _ _)]
          · nlinarith [hu.2.2, hlo.trans_le (min_le_right _ _)]
        · subst e
          rcases le_total 0 σ with hs | hs
          · nlinarith [hu.2.2, (le_max_right _ _).trans_lt hhi]
          · nlinarith [hu.2.1, (le_max_left _ _).trans_lt hhi])
      (fun u hu h₁ h₂ => ⟨Ioo_subset_Icc_self hu, h₁.le, h₂.le⟩)
      (fun j u _ => by obtain rfl := Fin.fin_one_eq_zero j; exact hcrit u)
    exact ⟨hf, invHor_cell_line_piece hC N hN hP contDiff_snake hc₀ hc₁ hαβ hσ hlo hhi
      (fun u hu => by rw [deriv_snake]; exact hd u hu) hf⟩
  -- the pieces at the given levels
  rcases hO' with rfl | rfl
  · rcases hI with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · obtain ⟨h', hi⟩ := piece (-6) (-5 / 2) 1 (by norm_num) one_ne_zero
        (by rw [e₁, e₂]; norm_num [snake]) (by rw [e₁, e₂]; norm_num [snake])
        (fun u hu => by nlinarith [hu.1, hu.2])
      refine N.invHor_cell_restrict_of_pieces hC _ _ h
          (fun _ : Fin 1 => Prod.snd ⁻¹' Ioo (-6) (-5 / 2))
        (fun _ => isOpen_Ioo.preimage continuous_snd)
        (fun _ v hv => show v.2 < -3 / 2 by linarith [(hv : v.2 ∈ Ioo _ _).2])
        (fun β β' hne => absurd (Subsingleton.elim β β') hne) (fun v _ hvO hb => ⟨0, ?_⟩)
        (fun _ => h') fun _ => hi
      have hb' : -6 < snake v.2 ∧ snake v.2 < -5 := e₁ ▸ e₂ ▸ hb 1
      have hv : v.2 < -3 / 2 := hvO
      simp only [snake] at hb'
      constructor <;> by_contra hne <;> rw [not_lt] at hne <;>
        nlinarith [sq_nonneg (v.2 + 2), sq_nonneg v.2]
    · obtain ⟨h', hi⟩ := piece (-4) (-2) 1 (by norm_num) one_ne_zero
        (by rw [e₁, e₂]; norm_num [snake]) (by rw [e₁, e₂]; norm_num [snake])
        (fun u hu => by nlinarith [hu.1, hu.2])
      refine N.invHor_cell_restrict_of_pieces hC _ _ h (fun _ : Fin 1 => Prod.snd ⁻¹' Ioo (-4) (-2))
        (fun _ => isOpen_Ioo.preimage continuous_snd)
        (fun _ v hv => show v.2 < -3 / 2 by linarith [(hv : v.2 ∈ Ioo _ _).2])
        (fun β β' hne => absurd (Subsingleton.elim β β') hne) (fun v _ hvO hb => ⟨0, ?_⟩)
        (fun _ => h') fun _ => hi
      have hb' : 1 / 2 < snake v.2 ∧ snake v.2 < 5 / 6 := e₁ ▸ e₂ ▸ hb 1
      have hv : v.2 < -3 / 2 := hvO
      simp only [snake] at hb'
      constructor <;> by_contra hne <;> rw [not_lt] at hne <;>
        nlinarith [sq_nonneg (v.2 + 2), sq_nonneg v.2,
            mul_nonneg (sub_nonneg.2 hne) (sq_nonneg (v.2 + 2))]
  · rcases hI with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · refine N.invHor_cell_restrict_of_pieces hC _ _ h (fun β : Fin 0 => β.elim0)
        (fun β => β.elim0) (fun β => β.elim0) (fun β => β.elim0) (fun v _ hvO hb => ?_)
        (fun β => β.elim0) fun β => β.elim0
      have hb' : -6 < snake v.2 ∧ snake v.2 < -5 := e₁ ▸ e₂ ▸ hb 1
      have hv : -3 / 2 < v.2 := hvO
      simp only [snake] at hb'
      nlinarith [mul_nonneg (sq_nonneg v.2) (show (0 : ℝ) ≤ v.2 + 3 by linarith)]
    · obtain ⟨h₀, hi₀⟩ := piece (-3 / 2) 0 (-1) (by norm_num) (by norm_num)
        (by rw [e₁, e₂]; norm_num [snake]) (by rw [e₁, e₂]; norm_num [snake])
        (fun u hu => by nlinarith [hu.1, hu.2])
      obtain ⟨h₁, hi₁⟩ := piece 0 2 1 (by norm_num) one_ne_zero
        (by rw [e₁, e₂]; norm_num [snake]) (by rw [e₁, e₂]; norm_num [snake])
        (fun u hu => by nlinarith [hu.1, hu.2])
      let P : Fin 2 → Set (LineSpace a) := ![Prod.snd ⁻¹' Ioo (-3 / 2) 0, Prod.snd ⁻¹' Ioo 0 2]
      have hP' : ∀ β, IsOpen (P β) := Fin.forall_fin_two.2
        ⟨isOpen_Ioo.preimage continuous_snd, isOpen_Ioo.preimage continuous_snd⟩
      have hd : Disjoint (P 0) (P 1) := Set.disjoint_left.2
        fun v (hv : v.2 ∈ Ioo _ _) (hv' : v.2 ∈ Ioo _ _) => absurd hv.2 (not_lt.2 hv'.1.le)
      refine N.invHor_cell_restrict_of_pieces hC _ _ h P hP'
        (Fin.forall_fin_two.2 ⟨fun v (hv : v.2 ∈ Ioo _ _) => hv.1,
          fun v (hv : v.2 ∈ Ioo _ _) => show -3 / 2 < v.2 by linarith [hv.1]⟩)
        (show ∀ β β', β ≠ β' → Disjoint (P β) (P β') from Fin.forall_fin_two.2
          ⟨Fin.forall_fin_two.2 ⟨fun e => absurd rfl e, fun _ => hd⟩,
            Fin.forall_fin_two.2 ⟨fun _ => hd.symm, fun e => absurd rfl e⟩⟩)
        (fun v _ hvO hb => ?_) (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (Fin.forall_fin_two.2 ⟨hi₀, hi₁⟩)
      have hb' : 1 / 2 < snake v.2 ∧ snake v.2 < 5 / 6 := e₁ ▸ e₂ ▸ hb 1
      have hv : -3 / 2 < v.2 := hvO
      simp only [snake] at hb'
      rcases lt_trichotomy v.2 0 with h0 | h0 | h0
      · exact ⟨0, hv, h0⟩
      · rw [h0] at hb'; norm_num at hb'
      · refine ⟨1, h0, ?_⟩
        show v.2 < 2
        by_contra hne
        rw [not_lt] at hne
        nlinarith [sq_nonneg v.2, mul_nonneg (sub_nonneg.2 hne) (sq_nonneg v.2)]

/-- **The half of the function below its middle level is invertible.** -/
theorem invVert_cell_snake_lower (hC : IsSymmetricMonoidalComplete C) (hP : AxisInvertible Z N)
    (hN : N.carrier = sphereProd a ×ˢ univ) (J : IntSimplex 1 0)
    (hc₀ : J.b 0 (ExtSimplex.vertex 0) < c₀) (hc₁ : c₀ < J.a 1 (ExtSimplex.vertex 0))
    (h : N.Fits (axisFun c₀ snake) (birthCuts J)) :
    InvVert C Z (N.cell (axisFun c₀ snake) (contDiff_axisFun contDiff_snake) (birthCuts J) h) := by
  have hc : ∀ j : Fin 2, ¬(J.a j (ExtSimplex.vertex 0) ≤ c₀ ∧ c₀ ≤ J.b j (ExtSimplex.vertex 0)) :=
    Fin.forall_fin_two.2 ⟨fun h => absurd h.2 (not_le.2 hc₀), fun h => absurd h.1 (not_le.2 hc₁)⟩
  let T : ℝ × ℝ → ℝ := fun z => z.1 ^ 3 / 3 + (1 - z.2) * z.1 ^ 2 + z.2 * z.1
  have hT : ContDiff ℝ ∞ T := (((contDiff_fst.pow 3).div_const 3).add
    ((contDiff_const.sub contDiff_snd).mul (contDiff_fst.pow 2))).add
      (contDiff_snd.mul contDiff_fst)
  have hTd : ∀ r u : ℝ, deriv (fun x => T (x, r)) u = u ^ 2 + (1 - r) * (2 * u) + r := fun r u => by
    refine (((((hasDerivAt_id u).fun_pow 3).div_const 3).add
      (((hasDerivAt_id u).fun_pow 2).const_mul (1 - r))).add
        ((hasDerivAt_id u).const_mul r) |>.congr_deriv ?_).deriv
    simp
  have hbd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u, -6 ≤ T (u, r) → T (u, r) ≤ 6 → u ∈ Icc (-6) 6 := by
    intro r hr u h₁ h₂
    simp only [T] at h₁ h₂
    constructor <;> by_contra h <;> rw [not_le] at h
    · nlinarith [hr.1, hr.2, mul_nonneg hr.1 (sq_nonneg u), sq_nonneg u,
        mul_pos (show (0 : ℝ) < -u - 6 by linarith) (show (0 : ℝ) < u ^ 2 by nlinarith)]
    · nlinarith [hr.1, hr.2, mul_nonneg (sub_nonneg.2 hr.2) (sq_nonneg u),
        mul_nonneg hr.1 (show (0 : ℝ) ≤ u by linarith),
        mul_pos (sub_pos.2 h) (show (0 : ℝ) < u ^ 2 by nlinarith)]
  have hT0 : ∀ u, T (u, 0) = snake u := fun u => by simp [T, snake]
  have hN' : N.carrier = sphereProd a ×ˢ (univ : Set ℝ) := hN
  -- the whole slab
  have hh : N.FitsHomotopy (fun z => ![c₀, T (z.1.2, z.2)])
      ((snakeCuts J).select (𝟙 _) (SimplexCategory.δ 1))
      ((snakeCuts J).select (𝟙 _) (SimplexCategory.δ 1)) := by
    refine fitsHomotopy_axis N isOpen_univ hN' (s := fun _ => c₀) contDiff_const hT
      (isCompact_Icc (a := (-6 : ℝ)) (b := 6)) (subset_univ _)
      (fun r u _ h₁ h₂ => ?_) (fun r v _ _ j hj => ?_) (fun r j u _ h₁ h₂ e => ?_)
    · rw [Cuts.lerp_self] at h₁ h₂
      exact hbd r r.2 u (le_of_lt h₁) (le_of_lt h₂)
    · rw [Cuts.lerp_self] at hj
      exact hc j hj
    · rw [Cuts.lerp_self] at h₁ h₂
      rw [hTd] at e
      obtain ⟨h0, h0'⟩ := r.2
      have hu2 : -2 ≤ u ∧ u ≤ 0 := by
        constructor <;> by_contra hh <;> rw [not_le] at hh <;> nlinarith
      have hval : -5 < T (u, r) ∧ T (u, r) < 5 := by
        simp only [T]
        constructor <;>
          nlinarith [mul_nonneg h0 (sq_nonneg u), mul_nonneg (sub_nonneg.2 h0') (sq_nonneg u)]
      revert j
      refine Fin.forall_fin_two.2 ⟨fun _ h₂ => ?_, fun h₁ _ => ?_⟩
      · exact absurd (show T (u, r) ≤ -5 from h₂) (not_le.2 hval.1)
      · exact absurd (show 5 ≤ T (u, r) from h₁) (not_le.2 hval.2)
  have e := N.piZero_mk_cell_eq_of_homotopy
    (contDiff_pair contDiff_const (hT.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
    hh
  have hfull : N.Fits (axisFun c₀ snake) (snakeCuts J) := by
    refine (fitsHomotopy_axis N isOpen_univ hN' (s := fun _ => c₀) contDiff_const
      (τ := fun z => snake z.1) (contDiff_snake.comp contDiff_fst) (I₀ := snakeCuts J)
      (I₁ := snakeCuts J)
      (isCompact_Icc (a := (-6 : ℝ)) (b := 6)) (subset_univ _) (fun r u _ h₁ h₂ => ?_)
      (fun r v _ _ j hj => ?_) (fun r j u _ h₁ h₂ hd => ?_)).left
    · rw [Cuts.lerp_self] at h₁ h₂
      exact snake_mem_Icc (le_of_lt h₁) (le_of_lt h₂)
    · rw [Cuts.lerp_self] at hj
      exact hc j hj
    · rw [Cuts.lerp_self] at h₁ h₂
      have e₁ : (snakeCuts J).left 1 j = ![-6, 1 / 2, 5] j := rfl
      have e₂ : (snakeCuts J).right 1 j = ![-5, 5 / 6, 6] j := rfl
      rw [e₁] at h₁; rw [e₂] at h₂
      simp only at h₁ h₂ hd
      rcases snake_of_deriv_eq_zero hd with e | e <;>
        obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
          rcases j with ⟨_ | _ | _ | j, hj⟩
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
            absurd hj (show ¬ j + 3 < 3 by omega)]
      all_goals simp [e] at h₁ h₂
      all_goals linarith
  let t := N.cell (axisFun c₀ snake) (contDiff_axisFun contDiff_snake) _ hfull
  have ht : InvVert C Z (t.vertFace 1) := by
    rw [Cell.vertFace, N.reindex_cell _ hfull]
    have e0 : axisFun (a := a) c₀ snake = fun v => ![c₀, T (v.2, 0)] :=
      funext fun v => by simp [axisFun, hT0]
    refine (invVert_congr hC ((congrArg SSet.π₀.mk (N.cell_congr (hfull.select _ _) hh.left e0
      rfl)).trans e)).2 (N.invVert_cell_of_regular hC _ _ fun v hv _ => ⟨(0, 1), ?_, ?_⟩)
    · rw [hN] at hv ⊢
      exact (mem_tangentSpace_sphereProd hv.1).2 fun k => Finset.sum_eq_zero fun _ _ => mul_zero _
    · have hT1 : ContDiff ℝ ∞ fun x : ℝ => T (x, 1) := hT.comp (contDiff_id.prodMk contDiff_const)
      have h2 := (hT1.differentiable (by simp) v.2).hasDerivAt.comp_hasFDerivAt v
        (hasFDerivAt_snd (𝕜 := ℝ) (E := (i : ι) → Fin (a i + 1) → ℝ) (F := ℝ) (p := v))
      show fderiv ℝ (fun w : LineSpace a => ![c₀, ((fun x => T (x, 1)) ∘ Prod.snd) w])
        v (0, 1) 1 ≠ 0
      rw [fderiv_pair_apply (differentiableAt_const _) h2.differentiableAt, h2.fderiv]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_apply,
        ContinuousLinearMap.coe_snd', hTd, smul_eq_mul]
      nlinarith [sq_nonneg v.2]
  have key := invVert_sides_of_invVert hC t ht (fun i => ?_) fun i => ⟨0, ?_⟩
  · have := key.1
    rwa [Cell.vertFace, N.reindex_cell _ hfull] at this
  · -- the two levels of the lower half
    simp only [Cell.vertFace, t, N.reindex_cell]
    let L : Cuts 1 0 :=
      ((snakeCuts J).select (𝟙 _) (SimplexCategory.δ 2)).select (𝟙 _) (SimplexCategory.δ i)
    have hL : (L.left 1 0 = -6 ∧ L.right 1 0 = -5) ∨
        (L.left 1 0 = 1 / 2 ∧ L.right 1 0 = 5 / 6) := by
      fin_cases i
      exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]
    have hLc : ∀ j, ¬(L.left 0 j ≤ c₀ ∧ c₀ ≤ L.right 0 j) := fun j => hc j
    have hcrit : ∀ j u, L.left 1 j ≤ snake u → snake u ≤ L.right 1 j → deriv snake u ≠ 0 := by
      intro j u h₁ h₂ hd
      obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
      rcases hL with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases snake_of_deriv_eq_zero hd with e | e <;>
        linarith [le_of_eq_of_le e₁.symm h₁, le_of_le_of_eq h₂ e₂]
    have hmem : ∀ u, L.left 1 0 ≤ snake u → snake u ≤ L.right 1 0 →
        u ∈ Icc (-6) 6 ∧ u ≠ -3 / 2 := by
      intro u h₁ h₂
      rcases hL with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at h₁ <;> rw [e₂] at h₂ <;>
        refine ⟨snake_mem_Icc (by linarith) (by linarith), fun hu => ?_⟩ <;>
        rw [hu] at h₁ h₂ <;> norm_num [snake] at h₁ h₂
    let K : Set ℝ := snake ⁻¹' Icc (L.left 1 0) (L.right 1 0)
    have hK : IsCompact K :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.preimage contDiff_snake.continuous)
        fun u hu => (hmem u hu.1 hu.2).1
    let P : Fin 2 → Set ℝ := ![Iio (-3 / 2), Ioi (-3 / 2)]
    have hPo : ∀ β, IsOpen (P β) := Fin.forall_fin_two.2 ⟨isOpen_Iio, isOpen_Ioi⟩
    have hPf : ∀ β, (N.restrict (Prod.snd ⁻¹' P β) ((hPo β).preimage continuous_snd)).Fits
        (axisFun c₀ snake) L := by
      intro β
      refine fits_axis N hN (hPo β) contDiff_snake hLc (K := K ∩ (P (1 - β))ᶜ)
        (hK.inter_right (hPo _).isClosed_compl) (fun u hu => ?_)
            (fun u hu h₁ h₂ => ⟨⟨h₁.le, h₂.le⟩, ?_⟩)
        fun j u _ => hcrit j u
      · have hne := (hmem u hu.1.1 hu.1.2).2
        have h2 := hu.2
        revert β
        exact Fin.forall_fin_two.2
          ⟨fun _ h2 => lt_of_le_of_ne (not_lt.1 (show ¬ -3 / 2 < u from h2)) hne,
            fun _ h2 => lt_of_le_of_ne (not_lt.1 (show ¬ u < -3 / 2 from h2)) hne.symm⟩
      · revert β
        exact Fin.forall_fin_two.2
          ⟨fun hu => show ¬ -3 / 2 < u from not_lt.2 (show u < -3 / 2 from hu).le,
            fun hu => show ¬ u < -3 / 2 from not_lt.2 (show -3 / 2 < u from hu).le⟩
    have hLf : N.Fits (axisFun c₀ snake) L := (hfull.select _ _).select _ _
    have hLu : (N.restrict univ isOpen_univ).Fits (axisFun c₀ snake) L :=
      hLf.restrict isOpen_univ isClosed_univ (subset_univ _) fun v _ _ => mem_univ v
    rw [← N.cell_restrict (contDiff_axisFun contDiff_snake) isOpen_univ hLf hLu
      fun v _ _ => mem_univ v]
    refine N.invHor_cell_restrict_of_pieces hC _ _ hLu (fun β => Prod.snd ⁻¹' P β)
      (fun β => (hPo β).preimage continuous_snd) (fun β => subset_univ _)
      (show ∀ β β', β ≠ β' → Disjoint (Prod.snd ⁻¹' P β) (Prod.snd ⁻¹' P β') from
        Fin.forall_fin_two.2
        ⟨Fin.forall_fin_two.2 ⟨fun e => absurd rfl e, fun _ => Disjoint.preimage _
            (Set.disjoint_left.2 fun u (hu : u < -3 / 2) (hu' : -3 / 2 < u) =>
                absurd hu hu'.not_gt)⟩,
          Fin.forall_fin_two.2 ⟨fun _ => Disjoint.preimage _
            (Set.disjoint_left.2 fun u (hu : -3 / 2 < u) (hu' : u < -3 / 2) =>
                absurd hu hu'.not_gt),
            fun e => absurd rfl e⟩⟩)
      (fun v _ _ hb => ?_) hPf fun β => ?_
    · rcases (hmem v.2 (hb 1).1.le (hb 1).2.le).2.lt_or_gt with hlt | hgt
      · exact ⟨0, hlt⟩
      · exact ⟨1, hgt⟩
    · refine invHor_cell_snake_side N hC hP hN hc₀ hc₁ hL (hPo β) ?_ (hPf β)
      fin_cases β
      exacts [Or.inl rfl, Or.inr rfl]
  · simp only [Cell.vertFace, Cell.horFace, t, N.reindex_cell]
    exact StructuredSubset.invObj_cell_of_forall_not_inBox hC N _ _ fun v _ hb =>
      hc _ ⟨(hb 0).1.le, (hb 0).2.le⟩

/-- **The piece round the minimum is invertible.** -/
theorem invVert_cell_snake_right (hC : IsSymmetricMonoidalComplete C) (hP : AxisInvertible Z N)
    (hN : N.carrier = sphereProd a ×ˢ univ) (J : IntSimplex 1 0)
    (hc₀ : J.b 0 (ExtSimplex.vertex 0) < c₀) (hc₁ : c₀ < J.a 1 (ExtSimplex.vertex 0))
    (h : (N.restrict (Prod.snd ⁻¹' Ioi (-3 / 2)) (isOpen_Ioi.preimage continuous_snd)).Fits
      (axisFun c₀ snake) (birthCuts J)) :
    InvVert C Z ((N.restrict (Prod.snd ⁻¹' Ioi (-3 / 2)) (isOpen_Ioi.preimage continuous_snd)).cell
      (axisFun c₀ snake) (contDiff_axisFun contDiff_snake) (birthCuts J) h) := by
  have hc : ∀ j : Fin 2, ¬(J.a j (ExtSimplex.vertex 0) ≤ c₀ ∧ c₀ ≤ J.b j (ExtSimplex.vertex 0)) :=
    Fin.forall_fin_two.2 ⟨fun h => absurd h.2 (not_le.2 hc₀), fun h => absurd h.1 (not_le.2 hc₁)⟩
  have hends : ∀ j : Fin 2, ((birthCuts J).left 1 j = -6 ∧ (birthCuts J).right 1 j = -5) ∨
      ((birthCuts J).left 1 j = 1 / 2 ∧ (birthCuts J).right 1 j = 5 / 6) :=
    Fin.forall_fin_two.2 ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hreg : ∀ j u, (birthCuts J).left 1 j ≤ snake u → snake u ≤ (birthCuts J).right 1 j →
      deriv snake u ≠ 0 := fun j u h₁ h₂ hd => by
    rcases hends j with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases snake_of_deriv_eq_zero hd with e | e <;>
      linarith [le_of_eq_of_le e₁.symm h₁, le_of_le_of_eq h₂ e₂]
  have hbox : ∀ u, (birthCuts J).left 1 0 ≤ snake u → snake u ≤ (birthCuts J).right 1 (1 : Fin 2) →
      u ∈ Icc (-6) 6 ∧ u ≠ -3 / 2 := fun u h₁ h₂ => by
    have a₁ : -6 ≤ snake u := h₁
    have a₂ : snake u ≤ 5 / 6 := h₂
    refine ⟨snake_mem_Icc a₁ (by linarith), fun hu => ?_⟩
    rw [hu] at a₂
    norm_num [snake] at a₂
  let K : Set ℝ := snake ⁻¹' Icc ((birthCuts J).left 1 0) ((birthCuts J).right 1 (1 : Fin 2))
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.preimage contDiff_snake.continuous)
      fun u hu => (hbox u hu.1 hu.2).1
  have hfull : N.Fits (axisFun c₀ snake) (birthCuts J) :=
    (fitsHomotopy_axis N isOpen_univ hN (s := fun _ => c₀) contDiff_const
      (τ := fun z => snake z.1) (contDiff_snake.comp contDiff_fst) (I₀ := birthCuts J)
      (I₁ := birthCuts J) hK (subset_univ _)
      (fun r u _ h₁ h₂ => by rw [Cuts.lerp_self] at h₁ h₂; exact ⟨h₁.le, h₂.le⟩)
      (fun r v _ _ j => by rw [Cuts.lerp_self]; exact hc j)
      (fun r j u _ h₁ h₂ => by rw [Cuts.lerp_self] at h₁ h₂; exact hreg j u h₁ h₂)).left
  have hleft : (N.restrict (Prod.snd ⁻¹' Iio (-3 / 2)) (isOpen_Iio.preimage continuous_snd)).Fits
      (axisFun c₀ snake) (birthCuts J) := by
    refine fits_axis N hN isOpen_Iio contDiff_snake hc (K := K ∩ (Ioi (-3 / 2))ᶜ)
      (hK.inter_right isOpen_Ioi.isClosed_compl) (fun u hu => ?_)
      (fun u hu h₁ h₂ => ⟨⟨h₁.le, h₂.le⟩, not_lt.2 (show u < -3 / 2 from hu).le⟩)
      fun j u _ => hreg j u
    exact lt_of_le_of_ne (not_lt.1 (show ¬ -3 / 2 < u from hu.2)) (hbox u hu.1.1 hu.1.2).2
  obtain ⟨q, hq, hq0, hq1⟩ := N.exists_pair_cell (contDiff_axisFun contDiff_snake) hfull
    (isOpen_Iio.preimage continuous_snd) (isOpen_Ioi.preimage continuous_snd)
    (Disjoint.preimage _ (Set.disjoint_left.2 fun u (hu : u < -3 / 2) (hu' : -3 / 2 < u) =>
      absurd hu hu'.not_gt)) hleft h
    fun v _ hb => (hbox v.2 (hb 1).1.le (hb 1).2.le).2.lt_or_gt
  have hside : ∀ (O : Set ℝ) (hO : IsOpen O), (O = Iio (-3 / 2) ∨ O = Ioi (-3 / 2)) →
      ∀ (hf : (N.restrict (Prod.snd ⁻¹' O) (hO.preimage continuous_snd)).Fits (axisFun c₀ snake)
        (birthCuts J)) (i : Fin 2),
      InvHor C Z (((N.restrict (Prod.snd ⁻¹' O) (hO.preimage continuous_snd)).cell
          (axisFun c₀ snake)
        (contDiff_axisFun contDiff_snake) _ hf).vertFace i) ∧
      ∃ j, InvObj C Z ((((N.restrict (Prod.snd ⁻¹' O) (hO.preimage continuous_snd)).cell
        (axisFun c₀ snake) (contDiff_axisFun contDiff_snake) _ hf).vertFace i).horFace
          j).toObj := by
    intro O hO hO' hf i
    simp only [Cell.vertFace, Cell.horFace, StructuredSubset.reindex_cell]
    refine ⟨invHor_cell_snake_side N hC hP hN hc₀ hc₁ ?_ hO hO' _,
      0, StructuredSubset.invObj_cell_of_forall_not_inBox hC _ _ _ fun v _ hb =>
        hc _ ⟨(hb 0).1.le, (hb 0).2.le⟩⟩
    fin_cases i
    exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]
  rw [← hq1]
  refine invVert_segalMorphism_of_fold hC q
    (by rw [hq]; exact invVert_cell_snake_lower N hC hP hN J hc₀ hc₁ hfull) ?_ ?_ 1 <;>
    refine Fin.forall_fin_two.2 ⟨fun i => ?_, fun i => ?_⟩
  · rw [hq0]; exact (hside _ isOpen_Iio (Or.inl rfl) hleft i).1
  · rw [hq1]; exact (hside _ isOpen_Ioi (Or.inr rfl) h i).1
  · rw [hq0]; exact (hside _ isOpen_Iio (Or.inl rfl) hleft i).2
  · rw [hq1]; exact (hside _ isOpen_Ioi (Or.inr rfl) h i).2

omit N in
/-- **The birth of two copies of a closed 1-morphism is invertible**: the second function is the
square of the coordinate of the line, cut on both sides of `0`, and the first one lies between
its intervals on the points over the box. -/
theorem invVert_cell_birth (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n (LineSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (hP : AxisInvertible Z N)
    {s : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s) {I : Cuts 1 1} (hbot : I.right 1 0 < 0)
    (htop : 0 < I.left 1 (1 : Fin 2))
    (hbetween : ∀ v ∈ N.carrier, v.2 ^ 2 ≤ I.right 1 (1 : Fin 2) →
      I.right 0 0 < s v ∧ s v < I.left 0 (1 : Fin 2))
    (h : N.Fits (fun v => ![s v, v.2 ^ 2]) I) :
    InvVert C Z (N.cell (fun v => ![s v, v.2 ^ 2]) (contDiff_pair hs (contDiff_snd.pow 2)) I
        h) := by
  have hR : 0 < I.right 1 (1 : Fin 2) := htop.trans ((I 1).lt 1 _)
  have hne : I.right 0 0 < I.left 0 (1 : Fin 2) := by
    have hx : (fun i => Pi.single 0 1 : (i : ι) → Fin (a i + 1) → ℝ) ∈ sphereProd a := fun i => by
      simp [Pi.single_apply, ite_pow]
    have := hbetween ((fun i => Pi.single 0 1), 0) (hN ▸ ⟨hx, mem_univ _⟩) (by simpa using hR.le)
    exact this.1.trans this.2
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hne
  have hcut : ∀ (x : ℝ) (I' : Cuts 1 1) (r : Icc (0 : ℝ) 1) (j : Fin 2), I' 0 = I 0 →
      I.right 0 0 < x ∧ x < I.left 0 (1 : Fin 2) →
      ¬((Cuts.lerp I I' r).left 0 j ≤ x ∧ x ≤ (Cuts.lerp I I' r).right 0 j) := by
    intro x I' r j e hx
    have el : I'.left 0 j = I.left 0 j := congrArg (fun K : IntSimplex 1 0 => K.a j _) e
    have er : I'.right 0 j = I.right 0 j := congrArg (fun K : IntSimplex 1 0 => K.b j _) e
    show ¬((1 - r.1) * I.left 0 j + r.1 * I'.left 0 j ≤ x ∧
      x ≤ (1 - r.1) * I.right 0 j + r.1 * I'.right 0 j)
    rw [el, er, ← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul]
    revert j
    exact Fin.forall_fin_two.2
      ⟨fun _ _ h => absurd h.2 (not_le.2 hx.1), fun _ _ h => absurd h.1 (not_le.2 hx.2)⟩
  have hsq : ∀ u : ℝ, deriv (fun x : ℝ => x ^ 2) u = 2 * u := fun u => by simp
  -- make the first function constant
  have hh₁ : N.FitsHomotopy
      (fun z => ![(1 - z.2) * s z.1 + z.2 * c₁, z.1.2 ^ 2]) I I := by
    refine fitsHomotopy_axis N isOpen_univ hN (τ := fun z => z.1 ^ 2)
      (s := fun z => (1 - z.2) * s z.1 + z.2 * c₁)
      (((contDiff_const.sub contDiff_snd).mul (hs.comp contDiff_fst)).add
        (contDiff_snd.mul contDiff_const)) (contDiff_fst.pow 2)
      (K := {u | u ^ 2 ≤ I.right 1 (1 : Fin 2)}) ?_ (subset_univ _)
      (fun r u _ _ h₂ => by rw [Cuts.lerp_self] at h₂; exact h₂.le)
      (fun r v hv hvK j => hcut _ I r j rfl
        (convex_Ioo _ _ (hbetween v hv hvK) (show c₁ ∈ Ioo _ _ from ⟨hc₁, hc₁'⟩)
          (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)))
      (fun r j u _ h₁ h₂ e => ?_)
    · refine (isCompact_Icc (a := -(I.right 1 (1 : Fin 2) + 1))
        (b := I.right 1 (1 : Fin 2) + 1)).of_isClosed_subset
          (isClosed_le (continuous_pow 2) continuous_const) fun u (hu : u ^ 2 ≤ _) => ?_
      constructor <;> nlinarith [sq_nonneg (u + 1), sq_nonneg (u - 1)]
    · rw [Cuts.lerp_self] at h₁ h₂
      rw [hsq] at e
      obtain rfl : u = 0 := by linarith
      revert j
      exact Fin.forall_fin_two.2
        ⟨fun _ h₂ => by
          have hb : (0 : ℝ) ^ 2 ≤ I.right 1 0 := h₂
          norm_num at hb
          linarith, fun h₁ _ => by
          have hb : I.left 1 (1 : Fin 2) ≤ (0 : ℝ) ^ 2 := h₁
          norm_num at hb
          linarith⟩
  -- move the intervals
  set J := birthCuts (I 0) with hJ
  let K₂ : ℝ := max (I.right 1 (1 : Fin 2)) (5 / 6)
  have hh₂ : N.FitsHomotopy (fun z => ![c₁, z.1.2 ^ 2]) I J := by
    refine fitsHomotopy_axis N isOpen_univ hN (τ := fun z => z.1 ^ 2) (s := fun _ => c₁)
      contDiff_const (contDiff_fst.pow 2) (K := Icc (-(K₂ + 1)) (K₂ + 1)) isCompact_Icc
      (subset_univ _) (fun r u _ _ h₂ => ?_) (fun r v _ _ j => hcut _ J r j rfl ⟨hc₁, hc₁'⟩)
      (fun r j u _ h₁ h₂ e => ?_)
    · have hb : u ^ 2 < (1 - r.1) * I.right 1 (1 : Fin 2) + r.1 * (5 / 6) := h₂
      have := le_max_left (I.right 1 (1 : Fin 2)) (5 / 6)
      have := le_max_right (I.right 1 (1 : Fin 2)) (5 / 6)
      constructor <;> nlinarith [r.2.1, r.2.2, sq_nonneg (u + 1), sq_nonneg (u - 1)]
    · rw [hsq] at e
      obtain rfl : u = 0 := by linarith
      revert j
      refine Fin.forall_fin_two.2 ⟨fun _ h₂ => ?_, fun h₁ _ => ?_⟩
      · have hb : (0 : ℝ) ^ 2 ≤ (1 - r.1) * I.right 1 0 + r.1 * (-5) := h₂
        rcases r.2.1.eq_or_lt with h0 | h0
        · rw [← h0] at hb; simp at hb; linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 r.2.2) (neg_nonneg.2 hbot.le)]
      · have hb : (1 - r.1) * I.left 1 (1 : Fin 2) + r.1 * (1 / 2) ≤ (0 : ℝ) ^ 2 := h₁
        rcases r.2.1.eq_or_lt with h0 | h0
        · rw [← h0] at hb; simp at hb; linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 r.2.2) htop.le]
  -- turn the square into the function with two critical points
  have hO : IsOpen (Prod.snd ⁻¹' Ioi (-3 / 2 : ℝ) : Set (LineSpace a)) :=
    isOpen_Ioi.preimage continuous_snd
  let T : ℝ × ℝ → ℝ := fun z => z.2 * (z.1 ^ 3 / 3) + z.1 ^ 2
  have hT : ContDiff ℝ ∞ T :=
    (contDiff_snd.mul ((contDiff_fst.pow 3).div_const 3)).add (contDiff_fst.pow 2)
  have hTd : ∀ r u : ℝ, deriv (fun x => T (x, r)) u = u * (r * u + 2) := fun r u => by
    refine ((((hasDerivAt_id u).fun_pow 3).div_const 3).const_mul r |>.add
      ((hasDerivAt_id u).fun_pow 2) |>.congr_deriv ?_).deriv
    simp
    ring
  have hNO : (N.restrict (Prod.snd ⁻¹' Ioi (-3 / 2)) hO).carrier =
      sphereProd a ×ˢ Ioi (-3 / 2 : ℝ) := by
    show N.carrier ∩ _ = _
    rw [hN]; ext w; simp
  have hh₃ : (N.restrict (Prod.snd ⁻¹' Ioi (-3 / 2)) hO).FitsHomotopy
      (fun z => ![c₁, T (z.1.2, z.2)]) J J := by
    refine fitsHomotopy_axis (N.restrict (Prod.snd ⁻¹' Ioi (-3 / 2)) hO) isOpen_Ioi hNO
      (s := fun _ => c₁) contDiff_const hT (K := Icc (-7 / 5) (7 / 5)) isCompact_Icc
      (fun u hu => show -3 / 2 < u by linarith [hu.1]) (fun r u hu _ h₂ => ?_)
      (fun r v _ _ j => ?_) (fun r j u hu h₁ h₂ e => ?_)
    · rw [Cuts.lerp_self] at h₂
      have hb : r.1 * (u ^ 3 / 3) + u ^ 2 < 5 / 6 := h₂
      have hu' : -3 / 2 < u := hu
      have : 0 ≤ u ^ 2 * (r.1 * (u / 3) + 1 / 2) := mul_nonneg (sq_nonneg u)
        (by nlinarith [r.2.1, r.2.2])
      constructor <;> nlinarith
    · rw [Cuts.lerp_self]
      have := hcut c₁ J 1 j rfl ⟨hc₁, hc₁'⟩
      rwa [Cuts.lerp_one] at this
    · rw [Cuts.lerp_self] at h₁ h₂
      rw [hTd, mul_eq_zero] at e
      rcases e with e | e
      · subst e
        revert j
        refine Fin.forall_fin_two.2 ⟨fun _ h₂ => ?_, fun h₁ _ => ?_⟩
        · have hb : T (0, r) ≤ -5 := h₂
          norm_num [T] at hb
        · have hb : 1 / 2 ≤ T (0, r) := h₁
          norm_num [T] at hb
      · nlinarith [r.2.1, r.2.2, hu.1, hu.2]
  have hbox : ∀ v ∈ N.carrier, J.InBox ![c₁, v.2 ^ 2] → v ∈ Prod.snd ⁻¹' Ioi (-3 / 2 : ℝ) :=
    fun v _ hb => by
      have h₂ : v.2 ^ 2 < 5 / 6 := (hb 1).2
      show -3 / 2 < v.2
      nlinarith
  have e0 : (fun v : LineSpace a => ![c₁, T (v.2, 0)]) = fun v => ![c₁, v.2 ^ 2] :=
    funext fun v => by simp [T]
  have e1 : (fun v : LineSpace a => ![c₁, T (v.2, 1)]) = axisFun c₁ snake :=
    funext fun v => by simp [T, axisFun, snake]
  have hr : (N.restrict (Prod.snd ⁻¹' Ioi (-3 / 2)) hO).Fits (axisFun c₁ snake) J := e1 ▸ hh₃.right
  have hr0 : (N.restrict (Prod.snd ⁻¹' Ioi (-3 / 2)) hO).Fits (fun v => ![c₁, v.2 ^ 2]) J :=
    e0 ▸ hh₃.left
  have key := invVert_cell_snake_right N hC hP hN (I 0) hc₁ hc₁' hr
  have hsm : ContDiff ℝ ∞ fun v : LineSpace a => ![c₁, v.2 ^ 2] :=
    contDiff_pair contDiff_const (contDiff_snd.pow 2)
  have t₁ := N.piZero_mk_cell_eq_of_homotopy (contDiff_pair
    (((contDiff_const.sub contDiff_snd).mul (hs.comp contDiff_fst)).add
      (contDiff_snd.mul contDiff_const)) ((contDiff_snd.comp contDiff_fst).pow 2)) hh₁
  have t₂ := N.piZero_mk_cell_eq_of_homotopy (contDiff_pair contDiff_const
    ((contDiff_snd.comp contDiff_fst).pow 2)) hh₂
  have t₃ := (N.restrict (Prod.snd ⁻¹' Ioi (-3 / 2)) hO).piZero_mk_cell_eq_of_homotopy
    (contDiff_pair contDiff_const (hT.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
    hh₃
  refine (invVert_congr hC
      ((((congrArg SSet.π₀.mk (N.cell_congr h hh₁.left (funext fun v => by simp)
    rfl)).trans t₁).trans ((congrArg SSet.π₀.mk (N.cell_congr hh₁.right hh₂.left
      (funext fun v => by simp) rfl)).trans t₂)).trans ?_)).2 key
  refine (congrArg SSet.π₀.mk ((N.cell_restrict (f := fun v => ![c₁, v.2 ^ 2]) hsm hO hh₂.right hr0
    hbox).symm.trans (StructuredSubset.cell_congr _ hr0 hh₃.left e0.symm rfl))).trans (t₃.trans ?_)
  exact congrArg SSet.π₀.mk (StructuredSubset.cell_congr _ hh₃.right hr e1 rfl)

end Torus

end HigherBord
