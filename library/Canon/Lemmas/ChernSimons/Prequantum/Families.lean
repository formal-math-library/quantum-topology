/-
Classifying maps of families of connections and the phases of their segments.
-/
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.ChernSimons.VariationFamilies

/-!
# Classifying maps of families of connections

A smooth family of connections on a bundle over a surface is one connection on the product with
the parameters, so with at most two parameters it has a classifying map, and with one parameter
two such maps are homotopic.  The phase of a segment of a map of `ℝ × Σ` is additive, vanishes
on degenerate segments and does not change under reparametrisation, and the equation of parallel
transport along a segment does not depend on the classifying map or on the cycle.

## Main definitions and results

* `ChernSimons.SurfaceBundle.IsFamilyMap`: classifying maps of families with parameters.
* `ChernSimons.SurfaceBundle.exists_familyMap`: their existence.
* `ChernSimons.UniversalData.segmentPhase_comp`,
  `ChernSimons.UniversalData.segmentPhase_comp_reparam`: the phases of segments.
* `ChernSimons.SurfaceBundle.exists_homotopy_of_pullback_eq`,
  `ChernSimons.segmentPhase_mul_of_homotopy`: homotopies of maps and the phases at their ends.
* `ChernSimons.segmentPhase_independent`: the independence of the transport equation.
-/

open Bundle MulOpposite Set Manifold Manifold.SmoothSimplex
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

namespace UniversalData

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y]

omit [IsManifold (𝓡 2) ∞ Y] in
/-- The pullback of the Chern–Weil form to a product of a line with a surface vanishes. -/
theorem pullback_chernWeilForm_line (k : ℝ × Y → D.B) :
    pullback (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB k D.chernWeilForm = 0 :=
  form_eq_zero_of_finrank_lt (by simp) _

/-- Two cylinders joined by a homotopy along which the Chern–Weil form pulls back to zero differ
by the phases of the cylinders swept by the ends. -/
theorem cylinderPhase_homotopy {g : ℝ × (ℝ × Y) → D.B}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB ∞ g)
    (hΩ : pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB g D.chernWeilForm = 0)
    {k₀ k₁ l₀ l₁ : ℝ × Y → D.B}
    (hk₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k₀)
    (hk₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k₁)
    (hl₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ l₀)
    (hl₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ l₁)
    (e₀ : ∀ p, g (0, p) = k₀ p) (e₁ : ∀ p, g (1, p) = k₁ p)
    (d₀ : ∀ s x, g (s, (0, x)) = l₀ (s, x)) (d₁ : ∀ s x, g (s, (1, x)) = l₁ (s, x))
    {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0) :
    D.cylinderPhase hk₀ y * D.cylinderPhase hl₁ y =
      D.cylinderPhase hk₁ y * D.cylinderPhase hl₀ y := by
  have e := cochain_cylinder_eq_of_homotopy 
    (h := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp D.cochain)
    D.cochain_mod_boundary hg hΩ
    hk₀ hk₁ hl₀ hl₁ e₀ e₁ d₀ d₁ hy
  rw [sub_eq_sub_iff_add_eq_add, add_comm] at e
  simp only [cylinderPhase, productPhase, cochainPhase_eq, ← Circle.coe_mul,
    ← AddCircle.toCircle_add]
  exact congrArg (fun x => (AddCircle.toCircle x : ℂ)) e

omit [IsManifold (𝓡 2) ∞ Y] in
/-- The phase of a segment is that of the cylinder of its parametrisation. -/
theorem productPhase_segment {k : ℝ × Y → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (a b : ℝ) (y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ) :
    D.productPhase hk (Finsupp.single (segmentPath a b) 1) y =
      D.cylinderPhase (k := fun p : ℝ × Y => k (a + p.1 * (b - a), p.2))
        (hk.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd)) y := by
  have hid : pushChain (f := id) (I := 𝓡 2) (J := 𝓡 2) contMDiff_id 2 y = y := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | single τ n => rw [pushChain_single]; rfl
  have haff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => a + s * (b - a) :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
  have hs : Finsupp.single (segmentPath a b) (1 : ℤ) =
      pushChain haff 1 (Finsupp.single unitPath 1) := by
    rw [pushChain_single]
    rfl
  unfold cylinderPhase productPhase
  conv_lhs => rw [hs, ← hid, crossOne_pushChain, pushChain_pushChain]

/-- The phase of a cylinder that does not depend on the parameter is one. -/
theorem cylinderPhase_const {k : ℝ × Y → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    {f : Y → D.B} (hf : ContMDiff (𝓡 2) D.IB ∞ f) (hkf : ∀ p, k p = f p.2)
    {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0) :
    D.cylinderPhase hk y = 1 := by
  rw [cylinderPhase, productPhase, cochainPhase_eq,
    cochain_const_cylinder_eq_zero D.cochain_mod_boundary hk hf hkf
      (form_eq_zero_of_finrank_lt (by simp) _) hy, AddCircle.toCircle_zero, Circle.coe_one]

variable {k : ℝ × Y → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
  {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0)

omit [IsManifold (𝓡 2) ∞ Y] in
/-- The phase of a segment has modulus one. -/
theorem norm_segmentPhase (a b : ℝ) (y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ) :
    ‖D.productPhase hk (Finsupp.single (segmentPath a b) 1) y‖ = 1 :=
  D.norm_cochainPhase _

include hy

/-- The phase of a degenerate segment is one. -/
theorem segmentPhase_self (a : ℝ) :
    D.productPhase hk (Finsupp.single (segmentPath a a) 1) y = 1 := by
  rw [productPhase_segment]
  exact D.cylinderPhase_const _ (f := fun x => k (a, x))
    (hk.comp (contMDiff_const.prodMk contMDiff_id)) (fun p => by simp) hy

include hk in
/-- The sides of the square swept in `ℝ` by a function of two variables. -/
theorem cylinderPhase_square {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 p.2)
    {k₀ k₁ l₀ l₁ : ℝ × Y → D.B}
    (hk₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k₀)
    (hk₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k₁)
    (hl₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ l₀)
    (hl₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ l₁)
    (e₀ : ∀ p : ℝ × Y, k (φ 0 p.1, p.2) = k₀ p) (e₁ : ∀ p : ℝ × Y, k (φ 1 p.1, p.2) = k₁ p)
    (d₀ : ∀ s x, k (φ s 0, x) = l₀ (s, x)) (d₁ : ∀ s x, k (φ s 1, x) = l₁ (s, x)) :
    D.cylinderPhase hk₀ y * D.cylinderPhase hl₁ y =
      D.cylinderPhase hk₁ y * D.cylinderPhase hl₀ y := by
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun w : ℝ × (ℝ × Y) => (φ w.1 w.2.1, w.2.2) :=
    (hφ.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  refine D.cylinderPhase_homotopy (hk.comp hψ) ?_ hk₀ hk₁ hl₀ hl₁ e₀ e₁ d₀ d₁ hy
  rw [Manifold.pullback_comp (hk.mdifferentiable (by simp)) (hψ.mdifferentiable (by simp)),
    D.pullback_chernWeilForm_line, Manifold.pullback_zero]

/-- **The phases of segments compose.** -/
theorem segmentPhase_comp (a b c : ℝ) :
    D.productPhase hk (Finsupp.single (segmentPath a c) 1) y =
      D.productPhase hk (Finsupp.single (segmentPath a b) 1) y *
        D.productPhase hk (Finsupp.single (segmentPath b c) 1) y := by
  simp only [productPhase_segment]
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ fun p : ℝ × Y => k (c, p.2) :=
    hk.comp (contMDiff_const.prodMk contMDiff_snd)
  have h := D.cylinderPhase_square hk hy
    (φ := fun s t => (a + s * (b - a)) * (1 - t) + t * c)
    (by fun_prop)
    (hk₀ := hk.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd))
    (hk₁ := hk.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd))
    (hl₀ := hk.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd))
    (hl₁ := hc) (e₀ := fun p => ?_) (e₁ := fun p => ?_) (d₀ := fun s x => ?_)
    (d₁ := fun s x => ?_)
    (k₀ := fun p => k (a + p.1 * (c - a), p.2)) (k₁ := fun p => k (b + p.1 * (c - b), p.2))
    (l₀ := fun p => k (a + p.1 * (b - a), p.2))
  · rw [D.cylinderPhase_const hc (f := fun x => k (c, x))
      (hk.comp (contMDiff_const.prodMk contMDiff_id)) (fun _ => rfl) hy, mul_one] at h
    rw [h, mul_comm]
  all_goals exact congrArg (fun r => k (r, _)) (by ring)

/-- **Reparametrisation keeps the phase of a segment.** -/
theorem segmentPhase_comp_reparam {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {k' : ℝ × Y → D.B}
    (hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k') (hk'k : ∀ t x, k' (t, x) = k (r t, x))
    (a b : ℝ) :
    D.productPhase hk' (Finsupp.single (segmentPath a b) 1) y =
      D.productPhase hk (Finsupp.single (segmentPath (r a) (r b)) 1) y := by
  simp only [productPhase_segment]
  have hc : ∀ u : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ fun p : ℝ × Y => k (u, p.2) :=
    fun u => hk.comp (contMDiff_const.prodMk contMDiff_snd)
  have hone : ∀ u : ℝ, D.cylinderPhase (hc u) y = 1 := fun u =>
    D.cylinderPhase_const (hc u) (f := fun x => k (u, x))
      (hk.comp (contMDiff_const.prodMk contMDiff_id)) (fun _ => rfl) hy
  have h := D.cylinderPhase_square hk hy
    (φ := fun s t => (1 - s) * r (a + t * (b - a)) + s * (r a + t * (r b - r a)))
    (by fun_prop)
    (hk₀ := hk'.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd))
    (hk₁ := hk.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd))
    (hl₀ := hc (r a)) (hl₁ := hc (r b))
    (e₀ := fun p => ?_) (e₁ := fun p => ?_) (d₀ := fun s x => ?_) (d₁ := fun s x => ?_)
    (k₀ := fun p => k' (a + p.1 * (b - a), p.2))
    (k₁ := fun p => k (r a + p.1 * (r b - r a), p.2))
  · rwa [hone, hone, mul_one, mul_one] at h
  all_goals simp [hk'k]
  all_goals exact congrArg (fun r => k (r, _)) (by ring)

end UniversalData

namespace SurfaceBundle

variable (P : SurfaceBundle I G)
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {EX' HX' : Type} [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [TopologicalSpace HX']
  {IX' : ModelWithCorners ℝ EX' HX'} {X' : Type} [TopologicalSpace X'] [ChartedSpace HX' X']

/-- A classifying map of a family of connections: a map of `X × P` that pulls the universal
connection back to the connection of the family, with no component along the parameters. -/
def IsFamilyMap (IX : ModelWithCorners ℝ EX HX) (γ : X → P.Connection)
    (K : X × P.bundle.E → D.bundle.E) : Prop :=
  ContMDiff (IX.prod P.IQ) D.IP ∞ K ∧ (∀ (g : G) x q, K (x, op g • q) = op g • K (x, q)) ∧
    ∀ z : X × P.bundle.E, D.connection (K z) ∘L mfderiv (IX.prod P.IQ) D.IP K z =
      (γ z.1).1 z.2 ∘L mfderiv (IX.prod P.IQ) P.IQ Prod.snd z

variable {P D} {IX : ModelWithCorners ℝ EX HX} {γ : X → P.Connection}
  {K : X × P.bundle.E → D.bundle.E}

theorem isClassifyingFamily_iff {γ : ℝ → P.Connection} {K : ℝ × P.bundle.E → D.bundle.E} :
    P.IsClassifyingFamily D γ K ↔ P.IsFamilyMap D 𝓘(ℝ, ℝ) γ K :=
  Iff.rfl

/-- A change of the parameters gives a classifying map of the composite family. -/
theorem IsFamilyMap.reparam (hK : P.IsFamilyMap D IX γ K) {r : X' → X}
    (hr : ContMDiff IX' IX ∞ r) :
    P.IsFamilyMap D IX' (fun x => γ (r x)) fun z => K (r z.1, z.2) := by
  have hg : ContMDiff (IX'.prod P.IQ) (IX.prod P.IQ) ∞
      fun w : X' × P.bundle.E => (r w.1, w.2) := (hr.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨hK.1.comp hg, fun g x q => hK.2.1 g _ q, fun z => ?_⟩
  have e1 : mfderiv (IX'.prod P.IQ) D.IP (fun w : X' × P.bundle.E => K (r w.1, w.2)) z =
      (mfderiv (IX.prod P.IQ) D.IP K (r z.1, z.2)).comp
        (mfderiv (IX'.prod P.IQ) (IX.prod P.IQ) (fun w : X' × P.bundle.E => (r w.1, w.2)) z) :=
    mfderiv_comp z (hK.1.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have e2 : mfderiv (IX'.prod P.IQ) P.IQ Prod.snd z =
      (mfderiv (IX.prod P.IQ) P.IQ Prod.snd (r z.1, z.2)).comp
        (mfderiv (IX'.prod P.IQ) (IX.prod P.IQ) (fun w : X' × P.bundle.E => (r w.1, w.2)) z) :=
    mfderiv_comp z (g := (Prod.snd : X × P.bundle.E → P.bundle.E)) mdifferentiableAt_snd
      (hg.mdifferentiableAt (by simp))
  rw [e1, e2, ← ContinuousLinearMap.comp_assoc, hK.2.2 (r z.1, z.2)]
  rfl

/-- A family map of a family along a curve of parameters is a classifying family. -/
theorem IsFamilyMap.isClassifyingFamily (hK : P.IsFamilyMap D IX γ K) {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) IX ∞ c) :
    P.IsClassifyingFamily D (fun t => γ (c t)) fun z => K (c z.1, z.2) :=
  hK.reparam hc

/-- The slices of a classifying map of a family classify the members. -/
theorem IsFamilyMap.slice (hK : P.IsFamilyMap D IX γ K) (x : X) :
    (fun q => K (x, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ x).1 :=
  PrincipalBundle.PullsBackToProd.slice (IX := 𝓘(ℝ, ℝ))
    (K := fun z : ℝ × P.bundle.E => K (x, z.2))
    (hK.reparam (r := fun _ : ℝ => x) contMDiff_const) 0

/-- A classifying map of a family covers a smooth map of the bases. -/
theorem IsFamilyMap.exists_base (hK : P.IsFamilyMap D IX γ K) :
    ∃ k : X × P.surface.carrier → D.B, ContMDiff (IX.prod (𝓡 2)) D.IB ∞ k ∧
      ∀ x q, k (x, P.bundle.proj q) = D.bundle.proj (K (x, q)) :=
  P.isSmooth.exists_baseMap_prod D.isSmooth hK.1 hK.2.1

variable (IX) in
/-- The connection on `X × P` of a smooth family of connections. -/
def familyConnection [IsManifold IX ∞ X] (γ : X → P.Connection) :
    letI := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := HX) X
    ∀ z : (P.bundle.prod X (Homeomorph.refl (X × P.surface.carrier))).E,
      TangentSpace (IX.prod P.IQ) z →L[ℝ] GroupLieAlgebra I G :=
  letI := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := HX) X
  fun z => (γ (show X × P.bundle.E from z).1).1 (show X × P.bundle.E from z).2 ∘L
    mfderiv (IX.prod P.IQ) P.IQ
      (fun q : (P.bundle.prod X (Homeomorph.refl (X × P.surface.carrier))).E =>
        (show X × P.bundle.E from q).2) z

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- It is a connection on the product bundle. -/
theorem isConnection_familyConnection [IsManifold IX ∞ X]
    (hγ : ContMDiff (IX.prod P.IQ.tangent) 𝓘(ℝ, E) ∞
      fun z : X × TangentBundle P.IQ P.bundle.E => @id E ((γ z.1).1 z.2.1 z.2.2)) :
    letI := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := HX) X
    haveI := P.bundle.isManifold_prodTotal P.IQ IX X
    (P.bundle.prod X (Homeomorph.refl (X × P.surface.carrier))).IsConnection I (IX.prod P.IQ)
      (P.isSmooth.prod IX X) (familyConnection IX γ) := by
  let _ := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := HX) X
  have := P.bundle.isManifold_prodTotal P.IQ IX X
  refine ⟨?_, fun g p v => ?_, fun p v => ?_⟩
  · exact hγ.comp (f := fun w : TangentBundle (IX.prod P.IQ) (X × P.bundle.E) =>
      (w.proj.1, tangentMap (IX.prod P.IQ) P.IQ Prod.snd w))
      ((contMDiff_fst.comp (contMDiff_proj (TangentSpace (IX.prod P.IQ)))).prodMk
        (contMDiff_snd.contMDiff_tangentMap le_rfl))
  · exact ((γ (show X × P.bundle.E from p).1).2.prod IX X).equivariant g p v
  · exact ((γ (show X × P.bundle.E from p).1).2.prod IX X).vertical p v

/-- **Smooth families with at most two parameters have classifying maps.** -/
theorem exists_familyMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V ≤ 2) {γ : V → P.Connection}
    (hγ : P.IsSmoothFamily γ) :
    ∃ (K : V × P.bundle.E → D.bundle.E) (k : V × P.surface.carrier → D.B),
      P.IsFamilyMap D 𝓘(ℝ, V) γ K ∧ ContMDiff (𝓘(ℝ, V).prod (𝓡 2)) D.IB ∞ k ∧
        ∀ v q, k (v, P.bundle.proj q) = D.bundle.proj (K (v, q)) := by
  have : SecondCountableTopology P.surface.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) P.surface.carrier
  have : SecondCountableTopology V := secondCountable_of_proper
  let _ := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := V) V
  have := P.bundle.isManifold_prodTotal P.IQ 𝓘(ℝ, V) V
  obtain ⟨F, hF, hFg, hFA⟩ := D.exists_connectionMap (𝓘(ℝ, V).prod (𝓡 2))
    (show Module.finrank ℝ _ ≤ 4 by simp; omega) _
    (P.bundle.prod V (Homeomorph.refl (V × P.surface.carrier))) (P.isSmooth.prod 𝓘(ℝ, V) V) _
    (isConnection_familyConnection (IX := 𝓘(ℝ, V)) hγ)
  have hK : P.IsFamilyMap D 𝓘(ℝ, V) γ F := ⟨hF, fun g v q => hFg g (v, q), hFA⟩
  obtain ⟨k, hk, hkK⟩ := hK.exists_base
  exact ⟨F, k, hK, hk, hkK⟩

/-- Smooth paths of connections have classifying families. -/
theorem exists_classifyingFamily {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) :
    ∃ (K : ℝ × P.bundle.E → D.bundle.E) (k : ℝ × P.surface.carrier → D.B),
      P.IsClassifyingFamily D γ K ∧ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k ∧
        ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)) :=
  exists_familyMap (by simp) hγ

/-- Two maps of `ℝ × P` that pull the universal connection back to one form are joined by a
homotopy whose map of bases kills the Chern–Weil form; at every parameter `t` its side is a path
of classifying maps of what the slice at `t` pulls back. -/
theorem exists_homotopy_of_pullback_eq {K K' : ℝ × P.bundle.E → D.bundle.E}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) D.IP ∞ K)
    (hKg : ∀ (g : G) t q, K (t, op g • q) = op g • K (t, q))
    (hK' : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) D.IP ∞ K')
    (hK'g : ∀ (g : G) t q, K' (t, op g • q) = op g • K' (t, q))
    (e : ∀ z, D.connection (K' z) ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K' z =
      D.connection (K z) ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K z) :
    ∃ (T : ℝ × (ℝ × P.bundle.E) → D.bundle.E) (g : ℝ × (ℝ × P.surface.carrier) → D.B),
      (∀ t (A : ∀ q : P.bundle.E, TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G),
        (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection A →
        PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A
          fun z : ℝ × P.bundle.E => T (z.1, (t, z.2))) ∧
      (∀ z, T (0, z) = K z) ∧ (∀ z, T (1, z) = K' z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB ∞ g ∧
      pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB g D.chernWeilForm = 0 ∧
      ∀ s t q, g (s, (t, P.bundle.proj q)) = D.bundle.proj (T (s, (t, q))) := by
  have : SecondCountableTopology P.surface.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) P.surface.carrier
  let _ := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := ℝ) ℝ
  have := P.bundle.isManifold_prodTotal P.IQ 𝓘(ℝ, ℝ) ℝ
  have hR := P.isSmooth.prod 𝓘(ℝ, ℝ) ℝ
  let C : ∀ z : (P.bundle.prod ℝ (Homeomorph.refl (ℝ × P.surface.carrier))).E,
      TangentSpace (𝓘(ℝ, ℝ).prod P.IQ) z →L[ℝ] GroupLieAlgebra I G :=
    fun z => D.connection (K z) ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K z
  have hC : PrincipalBundle.IsConnection I (𝓘(ℝ, ℝ).prod P.IQ)
      (P.bundle.prod ℝ (Homeomorph.refl (ℝ × P.surface.carrier))) hR C :=
    PrincipalBundle.isConnection_comp_mfderiv hR (hQ := D.isSmooth) hK
      (fun g z => hKg g z.1 z.2) D.isConnection
  obtain ⟨T, hT, hT0, hT1⟩ := D.exists_homotopy (𝓘(ℝ, ℝ).prod (𝓡 2))
    (show Module.finrank ℝ _ ≤ 3 by simp) _
    (P.bundle.prod ℝ (Homeomorph.refl (ℝ × P.surface.carrier))) hR C hC
    K ⟨hK, fun g z => hKg g z.1 z.2, fun _ => rfl⟩ K' ⟨hK', fun g z => hK'g g z.1 z.2, e⟩
  obtain ⟨g, hg, hgT, hg0⟩ := PrincipalBundle.PullsBackToProd.exists_base (pol := D.form)
    (show Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) < 4 by simp) D.isSmooth hR D.isConnection
    D.pullback_chernWeilForm hT
  change ℝ × (ℝ × P.bundle.E) → D.bundle.E at T
  refine ⟨T, g, fun t A hA => ?_, hT0, hT1, hg, hg0, fun s t q => hgT s (t, q)⟩
  have hi : ContMDiff P.IQ (𝓘(ℝ, ℝ).prod P.IQ) ∞ fun q : P.bundle.E => (t, q) :=
    contMDiff_const.prodMk contMDiff_id
  have hj : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ)) ∞
      fun z : ℝ × P.bundle.E => (z.1, (t, z.2)) :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
  refine ⟨hT.1.comp hj, fun g s q => hT.2.1 g s (t, q), fun z => ?_⟩
  have e1 : mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP (fun z : ℝ × P.bundle.E => T (z.1, (t, z.2))) z =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ)) D.IP T (z.1, (t, z.2))).comp
        (mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ))
          (fun z : ℝ × P.bundle.E => (z.1, (t, z.2))) z) :=
    mfderiv_comp z (hT.1.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have e2 : mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod P.IQ)
        (fun z : ℝ × P.bundle.E => (t, z.2)) z =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ)) (𝓘(ℝ, ℝ).prod P.IQ) Prod.snd
        (z.1, (t, z.2))).comp
        (mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ))
          (fun z : ℝ × P.bundle.E => (z.1, (t, z.2))) z) :=
    mfderiv_comp z (g := fun v : ℝ × (ℝ × P.bundle.E) => v.2)
      (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)) (hj.mdifferentiableAt (by simp))
  have e3 : mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod P.IQ)
        (fun z : ℝ × P.bundle.E => (t, z.2)) z =
      (mfderiv P.IQ (𝓘(ℝ, ℝ).prod P.IQ) (fun q : P.bundle.E => (t, q)) z.2).comp
        (mfderiv (𝓘(ℝ, ℝ).prod P.IQ) P.IQ Prod.snd z) :=
    mfderiv_comp z (g := fun q : P.bundle.E => (t, q)) (hi.mdifferentiableAt (by simp))
      mdifferentiableAt_snd
  have e4 : mfderiv P.IQ D.IP (fun q => K (t, q)) z.2 =
      (mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K (t, z.2)).comp
        (mfderiv P.IQ (𝓘(ℝ, ℝ).prod P.IQ) (fun q : P.bundle.E => (t, q)) z.2) :=
    mfderiv_comp z.2 (hK.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  calc _ = (D.connection (T (z.1, (t, z.2))) ∘L
        mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ)) D.IP T (z.1, (t, z.2))) ∘L
      mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ))
        (fun z : ℝ × P.bundle.E => (z.1, (t, z.2))) z := by
        rw [ContinuousLinearMap.comp_assoc, ← e1]
    _ = ((D.connection (K (t, z.2)) ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K (t, z.2)) ∘L
        mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ)) (𝓘(ℝ, ℝ).prod P.IQ) Prod.snd
          (z.1, (t, z.2))) ∘L
      mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ))
        (fun z : ℝ × P.bundle.E => (z.1, (t, z.2))) z :=
        congrArg (fun L => L ∘L _) (hT.2.2 (z.1, (t, z.2)))
    _ = _ := by
        rw [ContinuousLinearMap.comp_assoc, ← e2, e3, ← ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.comp_assoc (D.connection (K (t, z.2))), ← e4, hA.2.2]

end SurfaceBundle

variable {D} {P : SurfaceBundle I G}

/-- A vector of a line that vanishes at one classifying map and cycle vanishes. -/
theorem UniversalData.apply_eq_zero {A : P.Connection} {σ : D.line (P.field A).surface.orientation
    (P.field A).connection}
    {F F' : PrincipalBundle.connectionMaps D.connection A.1}
    {y y' : SmoothFundamentalCycle P.surface.orientation 2} (h : σ.1 F y = 0) :
    σ.1 F' y' = 0 := by
  obtain ⟨u, -, hu, hspan⟩ := D.exists_line_generator (hQ := P.isSmooth) A.2 P.surface.orientation
  obtain ⟨c, hc⟩ := hspan σ.1 σ.2
  rw [hc] at h ⊢
  have hc0 : c = 0 := (mul_eq_zero.1 h).resolve_right fun h' => by simpa [h'] using hu F y
  simp [hc0]

/-- **The phases of the two ends of a homotopy.** Let `g` be a homotopy of `k` to `k'` that kills
the Chern–Weil form and whose sides at `a` and `b` are covered by paths of classifying maps; then
vectors of the two lines compare the phases of `k` and `k'` on the segment. -/
theorem segmentPhase_mul_of_homotopy {A B : P.Connection} {a b : ℝ}
    {g : ℝ × (ℝ × P.surface.carrier) → D.B}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB ∞ g)
    (hg0 : pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB g D.chernWeilForm = 0)
    {k k' : ℝ × P.surface.carrier → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k')
    (hgk : ∀ p, g (0, p) = k p) (hgk' : ∀ p, g (1, p) = k' p)
    {La Lb : ℝ × P.bundle.E → D.bundle.E}
    (hLa : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A.1 La)
    (hLb : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection B.1 Lb)
    (hga : ∀ s q, g (s, (a, P.bundle.proj q)) = D.bundle.proj (La (s, q)))
    (hgb : ∀ s q, g (s, (b, P.bundle.proj q)) = D.bundle.proj (Lb (s, q)))
    {Fa Fa' : PrincipalBundle.connectionMaps D.connection A.1}
    {Fb Fb' : PrincipalBundle.connectionMaps D.connection B.1}
    (hFa : ∀ q, La (0, q) = Fa.1 q) (hFa' : ∀ q, La (1, q) = Fa'.1 q)
    (hFb : ∀ q, Lb (0, q) = Fb.1 q) (hFb' : ∀ q, Lb (1, q) = Fb'.1 q)
    (σ : D.line (P.field A).surface.orientation (P.field A).connection) (τ : D.line
        (P.field B).surface.orientation (P.field B).connection)
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    τ.1 Fb' y * (D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Fa y) =
      τ.1 Fb y *
        (D.productPhase hk' (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Fa' y) := by
  simp only [UniversalData.productPhase_segment]
  have haff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => a + s * (b - a) :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) ∞
      fun w : ℝ × (ℝ × P.surface.carrier) => (w.1, (a + w.2.1 * (b - a), w.2.2)) :=
    contMDiff_fst.prodMk (((haff.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_snd)
  have hside : ∀ t : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞
      fun p : ℝ × P.surface.carrier => g (p.1, (t, p.2)) := fun t =>
    hg.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))
  have e := D.cylinderPhase_homotopy (hg.comp hψ)
    (by rw [Manifold.pullback_comp (hg.mdifferentiable (by simp)) (hψ.mdifferentiable (by simp)),
      hg0, Manifold.pullback_zero])
    (k₀ := fun p => k (a + p.1 * (b - a), p.2)) (k₁ := fun p => k' (a + p.1 * (b - a), p.2))
    (hk.comp ((haff.comp contMDiff_fst).prodMk contMDiff_snd))
    (hk'.comp ((haff.comp contMDiff_fst).prodMk contMDiff_snd))
    (hside a) (hside b) (fun p => hgk _) (fun p => hgk' _) (fun s x => by simp)
    (fun s x => by simp) y.chainBoundary_eq_zero
  have hσ : σ.1 Fa' y = D.cylinderPhase (hside a) y.chain * σ.1 Fa y :=
    σ.2.1 y Fa Fa' La hLa hFa hFa' _ (hside a) hga
  have hτ : τ.1 Fb' y = D.cylinderPhase (hside b) y.chain * τ.1 Fb y :=
    τ.2.1 y Fb Fb' Lb hLb hFb hFb' _ (hside b) hgb
  rw [hσ, hτ]
  linear_combination (τ.1 Fb y * σ.1 Fa y) * e

/-- **The equation of transport along a segment does not depend on the classifying family or on
the cycle.** -/
theorem segmentPhase_independent {γ : ℝ → P.Connection}
    {K K' : ℝ × P.bundle.E → D.bundle.E} {k k' : ℝ × P.surface.carrier → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k')
    (hK : P.IsClassifyingFamily D γ K) (hK' : P.IsClassifyingFamily D γ K')
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    (hk'K : ∀ t q, k' (t, P.bundle.proj q) = D.bundle.proj (K' (t, q))) {a b : ℝ}
    {σ : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection} {τ : D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    {Fa Fa' : PrincipalBundle.connectionMaps D.connection (γ a).1}
    {Fb Fb' : PrincipalBundle.connectionMaps D.connection (γ b).1}
    (hFa : ∀ q, Fa.1 q = K (a, q)) (hFb : ∀ q, Fb.1 q = K (b, q))
    (hFa' : ∀ q, Fa'.1 q = K' (a, q)) (hFb' : ∀ q, Fb'.1 q = K' (b, q))
    {y : SmoothFundamentalCycle P.surface.orientation 2}
    (h : τ.1 Fb y = D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Fa y)
    (y' : SmoothFundamentalCycle P.surface.orientation 2) :
    τ.1 Fb' y' =
      D.productPhase hk' (Finsupp.single (segmentPath a b) 1) y'.chain * σ.1 Fa' y' := by
  simp only [UniversalData.productPhase_segment] at h ⊢
  have hka := fun (c : ℝ) => hk.comp
    ((contMDiff_const (c := c)).prodMk (contMDiff_id (I := 𝓡 2)))
  -- the change of the cycle
  have hc : τ.1 Fb y' = D.cylinderPhase (k := fun p => k (a + p.1 * (b - a), p.2))
      (hk.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)) y'.chain * σ.1 Fa y' := by
    obtain ⟨w, hw⟩ := y.exists_chainBoundary_eq_sub y'
    rw [τ.2.2 Fb y y' w hw _ (hka b) (fun q => by simp [hkK, hFb]),
      σ.2.2 Fa y y' w hw _ (hka a) (fun q => by simp [hkK, hFa]), h, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [UniversalData.cylinderPhase, UniversalData.productPhase,
      UniversalData.cochainPhase_eq, ← Circle.coe_mul, ← AddCircle.toCircle_add]
    rw [PrincipalBundle.cochain_cylinder_change_cycle (h := (QuotientAddGroup.mk' _).comp
      D.cochain) D.cochain_mod_boundary _ (D.pullback_chernWeilForm_line _) hw,
      pushChain_congr _ (hka b) (fun x => by simp) 3 w,
      pushChain_congr (f := fun x => k (a + 0 * (b - a), x)) _ (hka a) (fun x => by simp) 3 w]
    congr 2
    show (_ : AddCircle (1 : ℝ)) + _ = _
    rw [add_assoc (G := AddCircle (1 : ℝ)), sub_add_cancel]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      first
        | rfl
        | exact congrArg _ (pushChain_congr _ _ (fun x => by simp) 3 _)
  -- the change of the family
  have hK₁ : P.IsFamilyMap D 𝓘(ℝ, ℝ) γ K := hK
  obtain ⟨T, g, hT, hT0, hT1, hg, hg0, hgT⟩ := SurfaceBundle.exists_homotopy_of_pullback_eq
    hK.1 hK.2.1 hK'.1 hK'.2.1 fun z => (hK'.2.2 z).trans (hK.2.2 z).symm
  have e := segmentPhase_mul_of_homotopy (a := a) (b := b) hg hg0 hk hk'
    (fun p => by
      obtain ⟨t, x⟩ := p
      obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
      rw [hgT, hT0, hkK])
    (fun p => by
      obtain ⟨t, x⟩ := p
      obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
      rw [hgT, hT1, hk'K])
    (hT a _ (hK₁.slice a)) (hT b _ (hK₁.slice b)) (fun s q => hgT s a q) (fun s q => hgT s b q)
    (Fa := Fa) (Fa' := Fa') (Fb := Fb) (Fb' := Fb') (fun q => by rw [hT0, hFa])
    (fun q => by rw [hT1, hFa']) (fun q => by rw [hT0, hFb]) (fun q => by rw [hT1, hFb']) σ τ y'
  rw [UniversalData.productPhase_segment, UniversalData.productPhase_segment, ← hc] at e
  by_cases h0 : τ.1 Fb y' = 0
  · have hz : σ.1 Fa y' = 0 := by
      rw [h0] at hc
      refine (mul_eq_zero.1 hc.symm).resolve_left fun hp => ?_
      rw [UniversalData.cylinderPhase, UniversalData.productPhase] at hp
      have h1 := congrArg (fun c : ℂ => ‖c‖) hp
      simp [D.norm_cochainPhase] at h1
    rw [D.apply_eq_zero h0, D.apply_eq_zero hz, mul_zero]
  · exact mul_left_cancel₀ h0 ((mul_comm _ _).trans e)

end ChernSimons

end
