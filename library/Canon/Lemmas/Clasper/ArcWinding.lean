/-
Surgery on a strict tree clasper and equivalences of links do not change the angle by which an
arc component of a link winds with respect to a map from the manifold to the circle.
-/
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.Annulus
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.TorusStrand
import Canon.Lemmas.Clasper.TreeWinding
import Canon.Lemmas.Clasper.VerticalStringLinkLink

/-!
# `C_k`-moves and the winding of the arcs of a link

Let `w` be a continuous map from a Hausdorff manifold `M` to the circle.  Along an arc of a link
in `M` the map `w` has a continuous angle function, and the angle increases by a definite amount
from the initial point of the arc to its final point.  This file proves that the amount is the
same for two links related by an ambient isotopy relative to the end points or by a `C_k`-move,
and so for two `C_k`-equivalent links.  For closed components the corresponding statement is in
`Canon.Lemmas.Clasper.TreeWinding`.

The thickened torus is the example: a strand that turns once around the first circle of the
torus is not `C_k`-equivalent to the vertical arc, for any `k`.

## Main definitions and results

* `Clasper.SameAngle w α α'`: the paths `α` and `α'` on `[0, 1]` wind by the same angle with
  respect to `w`.
* `Clasper.Link.Equivalent.sameAngle`, `Clasper.Link.IsSurgery.sameAngle`,
  `Clasper.Link.CEquivalent.sameAngle`, `Clasper.Link.SimpleCEquivalent.sameAngle`.
* `Clasper.VerticalStringLink.Isotopic.angle_sub_eq`: isotopic string links in vertical position
  wind by the same angle along each strand.
* `Clasper.VerticalStringLink.not_simpleCEquivalent_toStringLink_trivial_torus`: in the
  thickened torus, the link of a string link isotopic to one that turns once around the first
  circle is not `C_k`-equivalent to the link of the trivial string link.
-/

open Set Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Clasper

/-! ### Paths that wind by the same angle -/

/-- The paths `α` and `α'` on `[0, 1]` wind by the same angle with respect to the map `w` to the
circle: whenever `β` and `β'` are continuous angle functions of `w ∘ α` and of `w ∘ α'`, they
increase by the same amount from `0` to `1`. -/
def SameAngle {X : Type*} (w : X → Circle) (α α' : unitInterval → X) : Prop :=
  ∀ β β' : ℝ → ℝ, Continuous β → Continuous β' →
    (∀ s : unitInterval, w (α s) = Circle.exp (β s)) →
    (∀ s : unitInterval, w (α' s) = Circle.exp (β' s)) → β 1 - β 0 = β' 1 - β' 0

section SameAngle

variable {X : Type*} {w : X → Circle} {α α' α'' : unitInterval → X}

/-- If `w ∘ α'` is the product of `w ∘ α` and the exponential of a continuous real function that
vanishes at `0` and at `1`, the two paths wind by the same angle. -/
theorem sameAngle_of_mul_exp {δ : unitInterval → ℝ} (hδ : Continuous δ) (h0 : δ 0 = 0)
    (h1 : δ 1 = 0) (h : ∀ t, w (α' t) = w (α t) * Circle.exp (δ t)) : SameAngle w α α' := by
  intro β β' hβ hβ' hα hα'
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add (f := fun s : unitInterval => β' s)
    (g := fun s : unitInterval => β s + δ s) (hβ'.comp continuous_subtype_val)
    ((hβ.comp continuous_subtype_val).add hδ) (fun s => by
      rw [← hα' s, h s, hα s, Circle.exp_add])
  have e0 := hm 0
  have e1 := hm 1
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, h0, h1, add_zero] at e0 e1
  linarith

/-- A path winds by the same angle as itself. -/
theorem SameAngle.refl (w : X → Circle) (α : unitInterval → X) : SameAngle w α α :=
  sameAngle_of_mul_exp (δ := fun _ => 0) continuous_const rfl rfl fun t => by
    rw [Circle.exp_zero, mul_one]

/-- The relation is symmetric. -/
theorem SameAngle.symm (h : SameAngle w α α') : SameAngle w α' α :=
  fun β β' hβ hβ' hα hα' => (h β' β hβ' hβ hα' hα).symm

/-- A continuous path on `[0, 1]` in the circle has a continuous angle function. -/
theorem exists_angle_of_continuous {c : unitInterval → Circle} (hc : Continuous c) :
    ∃ β : ℝ → ℝ, Continuous β ∧ ∀ s : unitInterval, c s = Circle.exp (β s) := by
  have hF : Continuous fun p : ℝ × ℝ => c (Set.projIcc 0 1 zero_le_one p.2) :=
    hc.comp (continuous_projIcc.comp continuous_snd)
  obtain ⟨G, hG⟩ := Circle.exists_lift_plane ⟨_, hF⟩
  refine ⟨fun t => G (0, t), G.continuous.comp (continuous_const.prodMk continuous_id),
    fun s => ?_⟩
  have h := hG (0, (s : ℝ))
  simp only [ContinuousMap.coe_mk, Set.projIcc_val] at h
  exact h.symm

/-- The relation is transitive across a path along which `w` is continuous. -/
theorem SameAngle.trans (h : SameAngle w α α') (hc : Continuous fun s => w (α' s))
    (h' : SameAngle w α' α'') : SameAngle w α α'' := by
  intro β β'' hβ hβ'' hα hα''
  obtain ⟨β', hβ', hα'⟩ := exists_angle_of_continuous hc
  exact (h β β' hβ hβ' hα hα').trans (h' β' β'' hβ' hβ'' hα' hα'')

end SameAngle

/-! ### Surgery on a tree clasper -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **Surgery on a tree clasper does not change the winding of an arc.**  In a Hausdorff
manifold, a map that realises surgery on a tree clasper without leaves for `γ` and fixes the two
end points of a path in `γ` carries the path to a path that winds by the same angle with respect
to every continuous map to the circle. -/
theorem GraphClasper.IsSurgeryMap.sameAngle [T2Space M] {γ : Set M} {G : GraphClasper o γ}
    (hT : G.IsTree) (hl : G.numLeaves = 0) {f : M → M} (hf : G.IsSurgeryMap f) {w : M → Circle}
    (hw : Continuous w) {α : unitInterval → M} (hα : Continuous α) (hαγ : ∀ t, α t ∈ γ)
    (hfα : Continuous fun t => f (α t)) (h0 : f (α 0) = α 0) (h1 : f (α 1) = α 1) :
    SameAngle w α fun t => f (α t) := by
  obtain ⟨N, κ, ν, htube, ⟨K, hK, hKN, hfK⟩, -, -, hinj, -⟩ := hf
  obtain ⟨θ, hθc, hθe⟩ := htube.exists_lift_of_isTree hT hl hw
  have hNo : IsOpen N := by
    obtain ⟨ends, twist, χ, hχ, rfl, -⟩ := htube
    exact hχ.isOpen_iUnion_image
  -- the map keeps the points of the path inside the neighbourhood
  have hfN : ∀ t, α t ∈ N → f (α t) ∈ N := by
    intro t ht
    by_cases hpK : α t ∈ K
    · by_contra hfp
      have e1 : f (f (α t)) = f (α t) := hfK _ fun h => hfp (hKN h)
      have e2 : f (α t) ∈ (tubeCores κ)ᶜ := fun h => hfp (htube.tubeCores_subset h)
      have e3 : f (α t) = α t := hinj e2 (htube.subset_compl_tubeCores (hαγ t)) e1
      rw [e3] at hfp
      exact hfp ht
    · rw [hfK _ hpK]
      exact ht
  refine sameAngle_of_mul_exp (δ := fun t => θ (f (α t)) - θ (α t))
    (continuous_iff_continuousAt.2 fun t => ?_) ?_ ?_ fun t => ?_
  · by_cases ht : α t ∈ N
    · have c1 : ContinuousAt (fun s => θ (f (α s))) t :=
        ContinuousAt.comp (g := θ) (f := fun s => f (α s))
          (hθc.continuousAt (hNo.mem_nhds (hfN t ht))) hfα.continuousAt
      have c2 : ContinuousAt (fun s => θ (α s)) t :=
        ContinuousAt.comp (g := θ) (f := α) (hθc.continuousAt (hNo.mem_nhds ht))
          hα.continuousAt
      exact c1.sub c2
    · have hK' : α t ∈ Kᶜ := fun h => ht (hKN h)
      have hev : ∀ᶠ s in 𝓝 t, (fun s => θ (f (α s)) - θ (α s)) s = (fun _ => (0 : ℝ)) s := by
        filter_upwards [hα.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hK')] with s hs
        show θ (f (α s)) - θ (α s) = 0
        rw [hfK _ hs, sub_self]
      exact (continuousAt_const.congr (Filter.EventuallyEq.symm hev))
  · show θ (f (α 0)) - θ (α 0) = 0
    rw [h0, sub_self]
  · show θ (f (α 1)) - θ (α 1) = 0
    rw [h1, sub_self]
  · show w (f (α t)) = w (α t) * Circle.exp (θ (f (α t)) - θ (α t))
    by_cases ht : α t ∈ N
    · rw [← hθe _ (hfN t ht), ← hθe _ ht, ← Circle.exp_add]
      congr 1
      ring
    · rw [hfK _ fun h => ht (hKN h), sub_self, Circle.exp_zero, mul_one]

namespace Link

variable {a c : ℕ} {P : Fin a × Bool → M}

/-- An arc of a link and of a result of surgery on a tree clasper without leaves for it wind by
the same angle with respect to every continuous map to the circle. -/
theorem IsSurgery.sameAngle [T2Space M] {γ γ' : Link I M P c} {G : GraphClasper o γ.carrier}
    (h : γ.IsSurgery G γ') (hT : G.IsTree) (hl : G.numLeaves = 0) {w : M → Circle}
    (hw : Continuous w) (i : Fin a) : SameAngle w (γ.arc i) (γ'.arc i) := by
  obtain ⟨f, hf, harc, -⟩ := h
  have e : γ'.arc i = fun t => f (γ.arc i t) := funext fun t => harc i t
  rw [e]
  refine hf.sameAngle hT hl hw (γ.continuous_arc i) (fun t => γ.arc_mem_carrier i t) ?_
    ((harc i 0).symm.trans ((γ'.arc_zero i).trans (γ.arc_zero i).symm))
    ((harc i 1).symm.trans ((γ'.arc_one i).trans (γ.arc_one i).symm))
  rw [← e]
  exact γ'.continuous_arc i

omit [IsManifold I 1 M] in
/-- An arc of two equivalent links winds by the same angle with respect to every continuous map
to the circle: the ambient isotopy fixes the end points of the arc. -/
theorem Equivalent.sameAngle {γ γ' : Link I M P c} (h : γ.Equivalent γ') {w : M → Circle}
    (hw : Continuous w) (i : Fin a) : SameAngle w (γ.arc i) (γ'.arc i) := by
  intro β β' hβ hβ' hγ hγ'
  obtain ⟨ψ, hsm, hψ0, hfix, harc, -⟩ := h
  obtain ⟨φ, hφ0, hφ⟩ := harc i
  have hφ1 := diffeomorph_Icc_apply_one hφ0
  have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := Set.projIcc_left _
  have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Set.projIcc_right _
  have hcφ : Continuous fun s : ℝ => φ (Set.projIcc 0 1 zero_le_one s) :=
    φ.continuous.comp continuous_projIcc
  have hc : Continuous fun s : ℝ => γ.arc i (φ (Set.projIcc 0 1 zero_le_one s)) :=
    (γ.continuous_arc i).comp hcφ
  have hF : Continuous fun p : ℝ × ℝ =>
      w (ψ p.1 (γ.arc i (φ (Set.projIcc 0 1 zero_le_one p.2)))) :=
    hw.comp (hsm.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd)))
  have hside0 : ∀ t, ψ t (γ.arc i (φ (Set.projIcc 0 1 zero_le_one 0))) = P (i, false) := by
    intro t
    rw [hp0, hφ0, γ.arc_zero]
    exact hfix t (i, false)
  have hside1 : ∀ t, ψ t (γ.arc i (φ (Set.projIcc 0 1 zero_le_one 1))) = P (i, true) := by
    intro t
    rw [hp1, hφ1, γ.arc_one]
    exact hfix t (i, true)
  have key := Circle.angle_sub_eq_of_homotopy_rel hF
    (fun t => by simp only [hside0]) (fun t => by simp only [hside1])
    (β := fun s => β (φ (Set.projIcc 0 1 zero_le_one s)))
    (β' := fun s => β' (Set.projIcc 0 1 zero_le_one s))
    (hβ.comp (continuous_subtype_val.comp hcφ))
    (hβ'.comp (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))))
    (fun s => by
      show w (ψ 0 (γ.arc i (φ (Set.projIcc 0 1 zero_le_one s)))) = _
      rw [hψ0]
      exact hγ _)
    (fun s => by
      show w (ψ 1 (γ.arc i (φ (Set.projIcc 0 1 zero_le_one s)))) = _
      rw [← hφ]
      exact hγ' _)
  simp only [hp0, hp1, hφ0, hφ1] at key
  simpa using key

/-- An arc of two links related by a `C_k`-move winds by the same angle with respect to every
continuous map to the circle. -/
theorem IsCMove.sameAngle [T2Space M] {k : ℕ} {γ γ' : Link I M P c} (h : γ.IsCMove o k γ')
    {w : M → Circle} (hw : Continuous w) (i : Fin a) : SameAngle w (γ.arc i) (γ'.arc i) := by
  obtain ⟨T, γ₁, hT, hS, -, hs, he⟩ := h
  exact (hs.sameAngle hT hS.2 hw i).trans (hw.comp (γ₁.continuous_arc i)) (he.sameAngle hw i)

/-- An arc of two links related by a simple `C_k`-move winds by the same angle with respect to
every continuous map to the circle. -/
theorem IsSimpleCMove.sameAngle [T2Space M] {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.IsSimpleCMove o k γ') {w : M → Circle} (hw : Continuous w) (i : Fin a) :
    SameAngle w (γ.arc i) (γ'.arc i) := by
  obtain ⟨T, γ₁, hT, hS, -, -, hs, he⟩ := h
  exact (hs.sameAngle hT hS.2 hw i).trans (hw.comp (γ₁.continuous_arc i)) (he.sameAngle hw i)

/-- An arc of two `C_k`-equivalent links winds by the same angle with respect to every
continuous map to the circle. -/
theorem CEquivalent.sameAngle [T2Space M] {k : ℕ} {γ γ' : Link I M P c}
    (h : CEquivalent o k γ γ') {w : M → Circle} (hw : Continuous w) (i : Fin a) :
    SameAngle w (γ.arc i) (γ'.arc i) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h1 | h1
    · exact h1.sameAngle hw i
    · exact h1.sameAngle hw i
  | refl x => exact SameAngle.refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans (hw.comp (y.continuous_arc i)) ih2

/-- An arc of two simply `C_k`-equivalent links winds by the same angle with respect to every
continuous map to the circle. -/
theorem SimpleCEquivalent.sameAngle [T2Space M] {k : ℕ} {γ γ' : Link I M P c}
    (h : SimpleCEquivalent o k γ γ') {w : M → Circle} (hw : Continuous w) (i : Fin a) :
    SameAngle w (γ.arc i) (γ'.arc i) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h1 | h1
    · exact h1.sameAngle hw i
    · exact h1.sameAngle hw i
  | refl x => exact SameAngle.refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans (hw.comp (y.continuous_arc i)) ih2

end Link

/-! ### String links in vertical position -/

namespace VerticalStringLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {S : Type*} [TopologicalSpace S] [ChartedSpace G S] {n : ℕ}
  {x : Fin n ↪ J.interior S}

/-- Isotopic string links in vertical position wind by the same angle along each strand, with
respect to every continuous map from the base to the circle: if `β` and `β'` are continuous
angle functions along the `i`-th strands, they increase by the same amount from the bottom to
the top. -/
theorem Isotopic.angle_sub_eq {γ γ' : VerticalStringLink J x} (h : γ.Isotopic γ')
    {w : S → Circle} (hw : Continuous w) (i : Fin n) {β β' : ℝ → ℝ} (hβ : Continuous β)
    (hβ' : Continuous β') (hγ : ∀ s : unitInterval, w (γ.strand i s) = Circle.exp (β s))
    (hγ' : ∀ s : unitInterval, w (γ'.strand i s) = Circle.exp (β' s)) :
    β 1 - β 0 = β' 1 - β' 0 := by
  obtain ⟨Γ, ⟨-, hs, -⟩, rfl, rfl⟩ := h
  have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := Set.projIcc_left _
  have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Set.projIcc_right _
  have hproj : Continuous fun s : ℝ => ((Set.projIcc (0 : ℝ) 1 zero_le_one s : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hF : Continuous fun p : ℝ × ℝ =>
      w ((Γ p.1).strand i (Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : unitInterval)) :=
    hw.comp ((hs i).continuous.comp (continuous_fst.prodMk (hproj.comp continuous_snd)))
  have key := Circle.angle_sub_eq_of_homotopy_rel hF
    (fun t => by
      show w ((Γ t).strand i (Set.projIcc (0 : ℝ) 1 zero_le_one 0 : unitInterval)) =
        w ((Γ 0).strand i (Set.projIcc (0 : ℝ) 1 zero_le_one 0 : unitInterval))
      rw [hp0, Set.Icc.coe_zero, (Γ t).strand_of_nonpos i le_rfl,
        (Γ 0).strand_of_nonpos i le_rfl])
    (fun t => by
      show w ((Γ t).strand i (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : unitInterval)) =
        w ((Γ 0).strand i (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : unitInterval))
      rw [hp1, Set.Icc.coe_one, (Γ t).strand_of_one_le i le_rfl,
        (Γ 0).strand_of_one_le i le_rfl])
    (β := fun s => β (Set.projIcc (0 : ℝ) 1 zero_le_one s : unitInterval))
    (β' := fun s => β' (Set.projIcc (0 : ℝ) 1 zero_le_one s : unitInterval))
    (hβ.comp hproj) (hβ'.comp hproj) (fun s => hγ _) (fun s => hγ' _)
  simp only [hp0, hp1] at key
  simpa using key

variable [FiniteDimensional ℝ F] [T2Space S] [IsManifold J ∞ S]
  [IsManifold (J.prod (𝓡∂ 1)) 1 (S × unitInterval)]

/-- If the links of two string links in vertical position are simply `C_k`-equivalent in the
thickened manifold, the string links wind by the same angle along each strand, and so do all
string links isotopic to them. -/
theorem angle_sub_eq_of_simpleCEquivalent {γ₀ γ γ₀' γ' : VerticalStringLink J x}
    (h : γ.Isotopic γ₀) (h' : γ'.Isotopic γ₀')
    {o : Manifold.Orientation (J.prod (𝓡∂ 1)) (S × unitInterval)} {k : ℕ}
    (hC : Link.SimpleCEquivalent o k γ.toStringLink γ'.toStringLink) {w : S → Circle}
    (hw : Continuous w) (i : Fin n) {β β' : ℝ → ℝ} (hβ : Continuous β) (hβ' : Continuous β')
    (hγ : ∀ s : unitInterval, w (γ₀.strand i s) = Circle.exp (β s))
    (hγ' : ∀ s : unitInterval, w (γ₀'.strand i s) = Circle.exp (β' s)) :
    β 1 - β 0 = β' 1 - β' 0 := by
  have hc : ∀ δ : VerticalStringLink J x, Continuous fun s : unitInterval => w (δ.strand i s) :=
    fun δ => hw.comp ((δ.contMDiff_strand i).continuous.comp continuous_subtype_val)
  obtain ⟨b, hb, hbγ⟩ := exists_angle_of_continuous (hc γ)
  obtain ⟨b', hb', hbγ'⟩ := exists_angle_of_continuous (hc γ')
  have e1 := h.angle_sub_eq hw i hb hβ hbγ hγ
  have e2 := h'.angle_sub_eq hw i hb' hβ' hbγ' hγ'
  have e3 := hC.sameAngle (w := fun p : S × unitInterval => w p.1) (hw.comp continuous_fst) i
    b b' hb hb' hbγ hbγ'
  linarith

/-- The same for `C_k`-equivalence. -/
theorem angle_sub_eq_of_cEquivalent {γ₀ γ γ₀' γ' : VerticalStringLink J x}
    (h : γ.Isotopic γ₀) (h' : γ'.Isotopic γ₀')
    {o : Manifold.Orientation (J.prod (𝓡∂ 1)) (S × unitInterval)} {k : ℕ}
    (hC : Link.CEquivalent o k γ.toStringLink γ'.toStringLink) {w : S → Circle}
    (hw : Continuous w) (i : Fin n) {β β' : ℝ → ℝ} (hβ : Continuous β) (hβ' : Continuous β')
    (hγ : ∀ s : unitInterval, w (γ₀.strand i s) = Circle.exp (β s))
    (hγ' : ∀ s : unitInterval, w (γ₀'.strand i s) = Circle.exp (β' s)) :
    β 1 - β 0 = β' 1 - β' 0 := by
  have hc : ∀ δ : VerticalStringLink J x, Continuous fun s : unitInterval => w (δ.strand i s) :=
    fun δ => hw.comp ((δ.contMDiff_strand i).continuous.comp continuous_subtype_val)
  obtain ⟨b, hb, hbγ⟩ := exists_angle_of_continuous (hc γ)
  obtain ⟨b', hb', hbγ'⟩ := exists_angle_of_continuous (hc γ')
  have e1 := h.angle_sub_eq hw i hb hβ hbγ hγ
  have e2 := h'.angle_sub_eq hw i hb' hβ' hbγ' hγ'
  have e3 := hC.sameAngle (w := fun p : S × unitInterval => w p.1) (hw.comp continuous_fst) i
    b b' hb hb' hbγ hbγ'
  linarith

/-! ### The thickened torus -/

/-- On the torus, the strand that turns once around the first circle while it rises at unit
speed is a string link with one strand in vertical position. -/
theorem isVerticalStringLink_aroundTorus
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    IsVerticalStringLink ((𝓡 1).prod (𝓡 1)) x
      (fun i t => (TorusStrand.turn (x i : Circle × Circle).1 t, (x i : Circle × Circle).2))
      fun _ t => t := by
  refine ⟨fun i => TorusStrand.contMDiff_torus (x i).1, fun _ => contDiff_id, ⟨1 / 4, by norm_num,
    fun i t ht => ?_⟩, fun i t => TorusStrand.mem_interior_torus _, fun _ t h0 h1 => ⟨h0, h1⟩,
    fun i t => Or.inr ?_, fun i j t t' _ hh => ⟨Subsingleton.elim i j, hh⟩⟩
  · refine ⟨?_, rfl⟩
    show (TorusStrand.turn (x i : Circle × Circle).1 t, (x i : Circle × Circle).2) = x i
    rcases ht with ht | ht
    · rw [TorusStrand.turn_of_le _ ht]
    · rw [TorusStrand.turn_of_ge _ (by linarith)]
  · rw [deriv_id'']
    exact one_ne_zero

/-- The string link in the thickened torus with one strand, which turns once around the first
circle of the torus while it rises from the bottom to the top at unit speed. -/
def aroundTorus (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    VerticalStringLink ((𝓡 1).prod (𝓡 1)) x :=
  ⟨(fun i t => (TorusStrand.turn (x i : Circle × Circle).1 t, (x i : Circle × Circle).2),
    fun _ t => t), isVerticalStringLink_aroundTorus x⟩

theorem aroundTorus_strand (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))
    (i : Fin 1) (t : ℝ) : (aroundTorus x).strand i t =
      (TorusStrand.turn (x i : Circle × Circle).1 t, (x i : Circle × Circle).2) := rfl

theorem aroundTorus_height (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))
    (i : Fin 1) (t : ℝ) : (aroundTorus x).height i t = t := rfl

variable {y : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)}

/-- In the thickened torus, let the strand of `γ₀` turn once around the first circle.  The link
of a string link isotopic to `γ₀` is not simply `C_k`-equivalent to the link of the trivial
string link, for any `k` and any orientation: the first coordinate of its strand winds by the
angle `2π`, that of the vertical arc by the angle `0`. -/
theorem not_simpleCEquivalent_toStringLink_trivial_torus
    {γ₀ γ : VerticalStringLink ((𝓡 1).prod (𝓡 1)) y}
    (h₀ : ∀ t, (γ₀.strand 0 t).1 = TorusStrand.turn (y 0 : Circle × Circle).1 t)
    (h : γ.Isotopic γ₀)
    (o : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
      ((Circle × Circle) × unitInterval)) (k : ℕ) :
    ¬ Link.SimpleCEquivalent o k γ.toStringLink (trivial y).toStringLink := by
  intro hC
  obtain ⟨a, ha⟩ := Circle.exp_surjective (y 0 : Circle × Circle).1
  have key := angle_sub_eq_of_simpleCEquivalent h (Isotopic.refl (trivial y)) hC
    (w := Prod.fst) continuous_fst 0 (β := fun t => a + 2 * π * TorusStrand.ramp t)
    (β' := fun _ => a)
    (continuous_const.add (continuous_const.mul TorusStrand.contDiff_ramp.continuous))
    continuous_const (fun s => by rw [h₀, ← ha, TorusStrand.turn_exp]) (fun _ => ha.symm)
  rw [TorusStrand.ramp_of_ge (by norm_num), TorusStrand.ramp_of_le (by norm_num)] at key
  have hπ := Real.two_pi_pos
  linarith

/-- The same for `C_k`-equivalence. -/
theorem not_cEquivalent_toStringLink_trivial_torus
    {γ₀ γ : VerticalStringLink ((𝓡 1).prod (𝓡 1)) y}
    (h₀ : ∀ t, (γ₀.strand 0 t).1 = TorusStrand.turn (y 0 : Circle × Circle).1 t)
    (h : γ.Isotopic γ₀)
    (o : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
      ((Circle × Circle) × unitInterval)) (k : ℕ) :
    ¬ Link.CEquivalent o k γ.toStringLink (trivial y).toStringLink := by
  intro hC
  obtain ⟨a, ha⟩ := Circle.exp_surjective (y 0 : Circle × Circle).1
  have key := angle_sub_eq_of_cEquivalent h (Isotopic.refl (trivial y)) hC
    (w := Prod.fst) continuous_fst 0 (β := fun t => a + 2 * π * TorusStrand.ramp t)
    (β' := fun _ => a)
    (continuous_const.add (continuous_const.mul TorusStrand.contDiff_ramp.continuous))
    continuous_const (fun s => by rw [h₀, ← ha, TorusStrand.turn_exp]) (fun _ => ha.symm)
  rw [TorusStrand.ramp_of_ge (by norm_num), TorusStrand.ramp_of_le (by norm_num)] at key
  have hπ := Real.two_pi_pos
  linarith

/-- The string link that turns once around the first circle of the torus is not isotopic to the
trivial string link. -/
theorem not_isotopic_aroundTorus_trivial
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    ¬ (aroundTorus x).Isotopic (trivial x) := by
  intro h
  obtain ⟨a, ha⟩ := Circle.exp_surjective (x 0 : Circle × Circle).1
  have key := h.angle_sub_eq (w := Prod.fst) continuous_fst 0
    (β := fun t => a + 2 * π * TorusStrand.ramp t) (β' := fun _ => a)
    (continuous_const.add (continuous_const.mul TorusStrand.contDiff_ramp.continuous))
    continuous_const
    (fun s => by
      show TorusStrand.turn (x 0 : Circle × Circle).1 s = _
      rw [← ha, TorusStrand.turn_exp])
    (fun _ => ha.symm)
  rw [TorusStrand.ramp_of_ge (by norm_num), TorusStrand.ramp_of_le (by norm_num)] at key
  have hπ := Real.two_pi_pos
  linarith

end VerticalStringLink

end Clasper
