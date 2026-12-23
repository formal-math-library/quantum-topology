/-
The surgery invariant of a graph in an open book through closures of diagrams.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Closure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Straighten
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.StraightTube
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Reparametrise
import Canon.Bridge.Proofs.CGP.PresentationLink
import Canon.Bridge.Proofs.CGP.State.Value.Pullback
import Canon.DGGPR.Proofs.Local.PresentedValues
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.Knot.LocallyPlanar
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# The value of a graph in an open book

A graph in the manifold of an open book is drawn off the closed braid.  When, after an isotopy
of space with compact support that carries short vertical segments at the braid to vertical
segments, for every colouring of the components the link and the graph are the round closure of a
diagram and the vertical ribbons of its boundary, the surgery invariant of the graph is the
surgery sum of the traces of the values of these diagrams.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.linkFigure`: the coloured closed braid, framed upwards.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.isGraphInvariant_closure`: the value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff Topology Real

universe w' v' u v

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- A component of a link of space, run once along the unit interval. -/
def linkStrand {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (i : Fin m) (s : ℝ) :
    ℝ × ℝ × ℝ :=
  Knot.coords3 (L i (2 * π * s))

/-- The link with coloured components, each directed along its parameter and framed by the
vertical vector. -/
def linkFigure {C : Type u} [Category.{v} C] {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (X : Fin m → C) : Figure C :=
  curvesFigure (linkStrand L) (fun _ _ => (0, 0, 1)) X

section Link

variable {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)

theorem contDiff_linkStrand (i : Fin m) : ContDiff ℝ ∞ (linkStrand L i) :=
  Knot.coords3.contDiff.comp ((L.contDiff i).comp (contDiff_const.mul contDiff_id))

theorem periodic_linkStrand (i : Fin m) : Function.Periodic (linkStrand L i) 1 := fun s => by
  simp only [linkStrand, mul_add, mul_one]
  exact congrArg _ (L.periodic i _)

theorem linkStrand_injective {i j : Fin m} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : linkStrand L i s = linkStrand L j s') :
    i = j ∧ (s = s' ∨ |s - s'| = 1) := by
  obtain ⟨rfl, l, hl⟩ := L.injective (Knot.coords3_injective h)
  refine ⟨rfl, ?_⟩
  have hl' : s - s' = l := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (by linear_combination hl)
  have h2 : |l| ≤ 1 := by
    have : |(l : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    exact_mod_cast this
  obtain rfl | rfl | rfl : l = -1 ∨ l = 0 ∨ l = 1 := by have := abs_le.1 h2; omega
  · exact Or.inr (by rw [hl']; norm_num)
  · exact Or.inl (by simpa [sub_eq_zero] using hl')
  · exact Or.inr (by rw [hl']; norm_num)

/-- The velocity of a component. -/
theorem deriv_linkStrand (i : Fin m) (s : ℝ) :
    deriv (linkStrand L i) s = Knot.coords3 ((2 * π) • deriv (L i) (2 * π * s)) := by
  have h := ((L.contDiff i).differentiable (by simp) (2 * π * s)).hasDerivAt.scomp s
    (by simpa using (hasDerivAt_id s).const_mul (2 * π))
  exact (Knot.coords3.hasFDerivAt.comp_hasDerivAt s h).deriv

/-- A closed braid turns about the axis: it is nowhere vertical. -/
theorem linearIndependent_linkStrand {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    (hL : Braid.IsClosedBraidFrom w f L) (i : Fin m) (s : ℝ) :
    LinearIndependent ℝ ![deriv (linkStrand L i) s, ((0 : ℝ), (0 : ℝ), (1 : ℝ))] := by
  have h1 := Braid.IsClosedBraid.angular_velocity_pos ⟨f, hL⟩ i (2 * π * s)
  rw [LinearIndependent.pair_iff, deriv_linkStrand]
  intro a b hab
  simp only [map_smul, Knot.coords3_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    mul_zero, mul_one, add_zero, Prod.mk_eq_zero] at hab
  obtain ⟨h₁, h₂, h₃⟩ := hab
  have ha : a = 0 := by
    by_contra ha
    have hπ : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have e₁ := ((mul_eq_zero.1 h₁).resolve_left ha)
    have e₂ := ((mul_eq_zero.1 h₂).resolve_left ha)
    rw [(mul_eq_zero.1 e₁).resolve_left hπ, (mul_eq_zero.1 e₂).resolve_left hπ] at h1
    simp at h1
  subst ha
  exact ⟨rfl, by simpa using h₃⟩

end Link

/-! ### The moved sphere -/

open Manifold in
/-- The end of an isotopy of space with compact support is the trace in space of a diffeomorphism
of the 3-sphere that preserves its orientation. -/
theorem exists_sphereExtension {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily univ Θ) :
    ∃ Ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).Preserves (sphereOrientation 3) Ξ ∧
      ∀ p, Ξ (CGP.sphereChart p) = CGP.sphereChart (Θ 1 p) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C, hC, -, hid⟩ := hΘ
  have hs : ∀ {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ g →
      ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => Skein.ofCoords3 (g (Knot.coords3 x)) := fun hg =>
    (Skein.ofCoords3.contDiff.comp (hg.comp Knot.coords3.contDiff)).contMDiff
  obtain ⟨h1, h2⟩ : ContDiff ℝ ∞ (Θ 1) ∧ ContDiff ℝ ∞ (Θ' 1) := by
    refine ⟨?_, hΘ'.contDiff 1⟩
    obtain ⟨Θ'', hΘ'', hinv'⟩ := hΘ'.exists_inverse
    have : Θ 1 = Θ'' 1 := funext fun x => by
      conv_lhs => rw [← (hinv' 1 (Θ 1 x)).1, (hinv 1 x).1]
    rw [this]
    exact hΘ''.contDiff 1
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => Skein.ofCoords3 (Θ 1 (Knot.coords3 x))
      invFun := fun x => Skein.ofCoords3 (Θ' 1 (Knot.coords3 x))
      left_inv := fun x => by
        simp only [Skein.coords3_ofCoords3, (hinv 1 _).1, Skein.ofCoords3_coords3]
      right_inv := fun x => by
        simp only [Skein.coords3_ofCoords3, (hinv 1 _).2, Skein.ofCoords3_coords3]
      contMDiff_toFun := hs h1
      contMDiff_invFun := hs h2 }
  have hK : IsCompact (Skein.ofCoords3 '' C) := hC.image Skein.ofCoords3.continuous
  have hψK : ∀ x, x ∉ Skein.ofCoords3 '' C → ψ x = x := fun x hx => by
    show Skein.ofCoords3 (Θ 1 (Knot.coords3 x)) = x
    rw [hid 1 _ fun h => hx ⟨_, h, Skein.ofCoords3_coords3 x⟩, Skein.ofCoords3_coords3]
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_sphere 3
  refine ⟨Knot.stereoExtendDiffeo ψ hK hψK, ?_, fun p => ?_⟩
  · refine Orientation.preserves_diffeomorph_of_eq_off (by simp) _ _ isPreconnected_univ
      (hK.image Knot.continuous_stereoInv).isClosed (subset_univ _)
      (fun x hx => Knot.stereoExtend_of_notMem hψK hx) (x₀ := Knot.spherePole) (mem_univ _) ?_
    rintro ⟨x, -, e⟩
    exact Knot.stereoInv_ne_spherePole x e
  · rw [CGP.sphereChart_eq_stereoInv, CGP.sphereChart_eq_stereoInv,
      Knot.stereoExtendDiffeo_apply, Knot.stereoExtend_stereoInv]
    show Knot.stereoInv (Skein.ofCoords3 (Θ 1 (Knot.coords3 (Skein.ofCoords3 p)))) = _
    rw [Skein.coords3_ofCoords3]

/-! ### The points of a figure -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- The points of the figure of a graph off the link form a compact set. -/
theorem isCompact_points {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hσ : Topology.IsOpenEmbedding fun y : L.toSphere.complement => σ y) {T : InManifold C o}
    {F : Figure C} (hT : T.figure = Figure.image J (σ ∘ CGP.sphereChart) F)
    (hF : ∀ p ∈ Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1, ∀ c t, p ≠ linkStrand L c t) :
    IsCompact (Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) := by
  set S := Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1
  have hmem : ∀ p ∈ S, CGP.sphereChart p ∈ L.toSphere.complement := fun p hp => by
    simp only [Knot.Link.mem_complement]
    intro c t e
    refine hF p hp c (t / (2 * π)) ?_
    have e' : L c t = Skein.ofCoords3 p :=
      Knot.stereoInv_injective (e.trans (CGP.sphereChart_eq_stereoInv p))
    rw [linkStrand, mul_div_cancel₀ _ (by positivity), e', Skein.coords3_ofCoords3]
  set S' : Set L.toSphere.complement := Subtype.val ⁻¹' (CGP.sphereChart '' S)
  have e₁ : Subtype.val '' S' = CGP.sphereChart '' S := image_preimage_eq_of_subset (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨_, hmem p hp⟩, rfl⟩)
  have e₂ : (fun y : L.toSphere.complement => σ y) '' S' = T.support := by
    rw [InManifold.support_eq_figure, show T.strands = T.figure.1 from rfl,
      show T.coupons = T.figure.2 from rfl, hT, Figure.image_fst_union_iUnion_range, image_comp,
      ← e₁, image_image]
  have h := (hσ.isInducing.isCompact_iff.2 (e₂ ▸ T.isCompact_support)).image continuous_subtype_val
  rw [e₁] at h
  have hemb : Topology.IsInducing CGP.sphereChart := by
    rw [funext CGP.sphereChart_eq_stereoInv]
    exact Knot.isOpenEmbedding_stereoInv.isInducing.comp
      (Function.LeftInverse.isEmbedding Skein.coords3_ofCoords3 Knot.coords3.continuous
        Skein.ofCoords3.continuous).isInducing
  exact hemb.isCompact_iff.2 h

/-! ### The value -/

variable {k : Type v} [Field k] [IsAlgClosed k]

section Value

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}

omit [IsAlgClosed k] [MonoidalLinear k C] in
/-- A closed diagram is presented by an expression with the scalar of its value. -/
theorem exists_isPresentedBy_value (hθ : TensorCat.IsRibbon θ)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {c : k}
    (h : Λ.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
      c • 𝟙 (Boundary.empty : Boundary C).evalObj) :
    ∃ G, Λ.IsPresentedBy G ∧ RibbonDiagramB.eval θ G = c • 𝟙 (𝟙_ C) := by
  obtain ⟨G, hG⟩ := Λ.exists_isPresentedBy_expression
  refine ⟨G, hG, ?_⟩
  obtain ⟨E, hE, hdef⟩ := hG
  have e : E.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
      c • 𝟙 (Boundary.empty : Boundary C).evalObj :=
    (hdef.presentedVal_eq hθ _ _).trans h
  have hv : (RibbonDiagramB.rowEval
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫
        RibbonDiagramB.eval θ G ≫ (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv =
      c • 𝟙 _ := (RibbonDiagramB.hasValue_presentedVal hθ G E hE).symm.trans e
  have h' := congrArg (fun f => (RibbonDiagramB.rowEval
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).inv ≫ f ≫
        (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom) hv
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
    Linear.comp_smul, Linear.smul_comp, Category.id_comp] at h'
  exact h'

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G} {g : C(M, X)}

/-- The signature of the moved framed link is that of the word. -/
theorem signature_mapDiffeo (P : Presentation φ w t d o g) (Tb : Knot.Tube P.link)
    (hlk : ∀ c, (Tb.toSphere.corePair c).sphereLinkingNumber 0 1 =
      ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (P.base c))
        (ReshetikhinTuraev.Component.mk w (P.base c)))
    (Ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ) :
    (((P.link.toSphere.mapDiffeo Ξ).linkingMatrix fun c =>
        ((Tb.toSphere.mapDiffeo Ξ).corePair c).sphereLinkingNumber 0 1).map
          (Int.cast : ℤ → ℝ)).signature = ReshetikhinTuraev.braidClosureValue.signature w := by
  have hL := P.isClosedBraidFrom
  have hbij : Function.Bijective fun c => ReshetikhinTuraev.Component.mk w (P.base c) := by
    refine ⟨fun c c' hcc => ?_, fun q => ?_⟩
    · obtain ⟨c₀, -, huniq⟩ := hL.1 (P.base c')
      exact (huniq c (Quotient.exact hcc)).trans
        (huniq c' (Equiv.Perm.SameCycle.refl _ _)).symm
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      obtain ⟨c, hc, -⟩ := hL.1 a
      exact ⟨c, Quotient.sound hc⟩
  have happ : ∀ a b, ((P.link.toSphere.mapDiffeo Ξ).linkingMatrix fun c =>
      ((Tb.toSphere.mapDiffeo Ξ).corePair c).sphereLinkingNumber 0 1) a b =
        ReshetikhinTuraev.linkingMatrix w (Equiv.ofBijective _ hbij a)
          (Equiv.ofBijective _ hbij b) := fun a b => by
    show (if a = b then _ else _) = _
    rcases eq_or_ne a b with rfl | hab
    · rw [if_pos rfl, show (Tb.toSphere.mapDiffeo Ξ).corePair a =
        (Tb.toSphere.corePair a).mapDiffeo Ξ from Knot.Link.ext fun _ _ => rfl,
        Knot.Link.sphereLinkingNumber_mapDiffeo _ _ hΞ, hlk]
      rfl
    · rw [if_neg hab, Knot.Link.sphereLinkingNumber_mapDiffeo _ _ hΞ,
        Knot.Link.sphereLinkingNumber_toSphere,
        ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL hab]
      rfl
  rw [ReshetikhinTuraev.braidClosureValue.signature, Matrix.signature, Matrix.signature,
    Matrix.posInertia_map_intCast_eq_of_equiv (Equiv.ofBijective _ hbij) _ _ happ,
    Matrix.negInertia_map_intCast_eq_of_equiv (Equiv.ofBijective _ hbij) _ _ happ]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The points that round closures read lie over the open square. -/
theorem mem_openSquare_of_mem_box {B : Boundary C} (E : Diagram B B)
    {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Prod.fst '' (E.figure ⊔ B.cylinder.map (stretchHeight 1 3)).1 ∪
      ⋃ q ∈ (E.figure ⊔ B.cylinder.map (stretchHeight 1 3)).2, range q.1) :
    (p.1, p.2.1) ∈ (fun q => (q.1, q.2.1)) '' E.support ∪ (fun a => a.1) '' B.pts := by
  rcases hp with ⟨z, hz | hz, rfl⟩ | hp
  · exact Or.inl ⟨_, E.fst_mem_support_of_mem_figure hz, rfl⟩
  · obtain ⟨z', ⟨a, ha, h, -, y₁, -, y₂, -, w', rfl⟩, rfl⟩ := hz
    exact Or.inr ⟨a, ha, rfl⟩
  · obtain ⟨q, hq, e, rfl⟩ := mem_iUnion₂.1 hp
    rcases hq with hq | ⟨q', hq', -⟩
    · exact Or.inl ⟨_, E.apply_mem_support_of_mem_figure hq e, rfl⟩
    · exact hq'.elim

/-- **The invariant of a graph in an open book.**  If an isotopy of space with compact support,
which keeps short vertical segments at the strands, carries the coloured closed braid and the
figure of the graph to the round closures of diagrams, the invariant is the surgery sum of the
traces of their values. -/
theorem isGraphInvariant_closure (hθ : TensorCat.IsModular k θ)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) [Fintype (TensorCat.SimpleClass C)]
    (P : Presentation φ w t d o g) (T : InManifold C o) (F : Figure C)
    (hF₁ : ∀ z ∈ F.1, ∀ c s, z.1 ≠ linkStrand P.link c s)
    (hF₂ : ∀ q ∈ F.2, ∀ e c s, q.1 e ≠ linkStrand P.link c s)
    (hT : T.figure = Figure.image J (P.surgery ∘ CGP.sphereChart) F)
    {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Manifold.IsSupportedFamily univ Φ)
    (hvert : ∃ ε > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) ε,
      Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
    {R b μ : ℝ} {τ : ℝ → ℝ} (hB : IsBox R b μ τ)
    (A : (Fin P.m → TensorCat.SimpleClass C) → Boundary C) (hA : ∀ col, (A col).IsCentred)
    (D : ∀ col, Diagram (A col) (A col))
    (hD : ∀ col, ((D col).figure ⊔ (A col).cylinder.map (stretchHeight 1 3)).map (boxMap R b μ τ) =
      (linkFigure P.link (fun j => (col j).out) ⊔ F).map (Φ 1)) :
    ReshetikhinTuraev.IsGraphInvariant k θ D₀ T 0
      (ReshetikhinTuraev.surgeryFactor k θ D₀ (ReshetikhinTuraev.braidClosureValue.signature w)
          P.m *
        ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) *
          TensorCat.endScalar k
            (TensorCat.ribbonTrace θ ((D col).presentedVal hθ.1.2 (hA col) (hA col)))) := by
  classical
  have := hθ.1.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  set col₀ : Fin P.m → TensorCat.SimpleClass C := fun _ => TensorCat.SimpleClass.unit k C
  -- a bound on the squares of all the diagrams
  set Q : Set (ℝ × ℝ) := ⋃ col, ((fun q => (q.1, q.2.1)) '' (D col).support ∪
    (fun a => a.1) '' (A col).pts)
  have hQc : IsCompact Q := isCompact_iUnion fun col =>
    ((D col).isCompact_support.image (by fun_prop)).union
      ((A col).finite.image _).isCompact
  have hQsq : Q ⊆ openSquare := iUnion_subset fun col => union_subset
    (image_subset_iff.2 fun q hq => ((D col).mem_openSquare_and_mem_Icc_of_mem_support hq).1)
    (image_subset_iff.2 fun a ha => (A col).mem_openSquare a ha)
  obtain ⟨y₁, hy₁, hy⟩ : ∃ y₁ < (1 : ℝ), ∀ q ∈ Q, q.1 ≤ y₁ ∧ q.2 ≤ y₁ := by
    rcases Q.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by simp [h]⟩
    · obtain ⟨q₀, hq₀, hmax⟩ := hQc.exists_isMaxOn h
        (f := fun q : ℝ × ℝ => max q.1 q.2) (by fun_prop)
      exact ⟨max q₀.1 q₀.2, max_lt (hQsq hq₀).1.2 (hQsq hq₀).2.2,
        fun q hq => max_le_iff.1 (hmax hq)⟩
  obtain ⟨Θb, hb, hgerm⟩ := hB.exists_straighten hy₁
  set Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun r x => Θb r (Φ r x)
  have hΘ : Manifold.IsSupportedFamily univ Θ := hb.comp hΦ
  have hΘbd : Differentiable ℝ (Θb 1) := (hb.contDiff 1).differentiable (by simp)
  obtain ⟨Ξ, hΞo, hΞ⟩ := exists_sphereExtension hΘ
  have hΘd : Differentiable ℝ (Θ 1) := (hΘ.contDiff 1).differentiable (by simp)
  have hΘi : Function.Injective (Θ 1) := (hΘ.bijective 1).1
  have hbd : Differentiable ℝ (boxMap R b μ τ) := by
    have := hB.contDiff.differentiable (by simp)
    unfold boxMap
    fun_prop
  -- the positions of the points in the boxes
  have hbox : ∀ col, ∀ p ∈ Prod.fst '' ((D col).figure ⊔
      (A col).cylinder.map (stretchHeight 1 3)).1 ∪ ⋃ q ∈ ((D col).figure ⊔
      (A col).cylinder.map (stretchHeight 1 3)).2, range q.1,
      p.1 ∈ Icc (0 : ℝ) y₁ ∧ p.2.1 ∈ Icc (0 : ℝ) y₁ := fun col p hp => by
    have hq : (p.1, p.2.1) ∈ Q := mem_iUnion.2 ⟨col, mem_openSquare_of_mem_box (D col) hp⟩
    exact ⟨⟨(hQsq hq).1.1.le, (hy _ hq).1⟩, (hQsq hq).2.1.le, (hy _ hq).2⟩
  have hfig : ∀ col, (linkFigure P.link (fun j => (col j).out) ⊔ F).map (Θ 1) =
      ((D col).figure ⊔ (A col).cylinder.map (stretchHeight 1 3)).map stadium := fun col => by
    rw [show Θ 1 = Θb 1 ∘ Φ 1 from rfl, ← Figure.map_map
      ((hΦ.contDiff 1).differentiable (by simp)) hΘbd, ← hD col, Figure.map_map hbd hΘbd]
    refine Figure.map_congr (fun z hz => ?_) fun q hq e => ?_
    · have h := hbox col z.1 (Or.inl ⟨z, hz, rfl⟩)
      exact hgerm _ ⟨h.1.1, h.1.2.trans hy₁.le⟩ h.2
    · have h := hbox col (q.1 e) (Or.inr (mem_iUnion₂.2 ⟨q, hq, e, rfl⟩))
      exact (hgerm _ ⟨h.1.1, h.1.2.trans hy₁.le⟩ h.2).self_of_nhds
  -- the moved link
  set S : Fin P.m → ℝ → ℝ × ℝ × ℝ := fun i s => Θ 1 (linkStrand P.link i s) with hS
  set N : Fin P.m → ℝ → ℝ × ℝ × ℝ := fun _ _ => (1, 0, 0) with hN
  obtain ⟨ε, hε, hvert⟩ := hvert
  set ε₀ := min ε (μ * (1 - y₁))
  have hε₀ : 0 < ε₀ := lt_min hε (mul_pos hB.scale_pos (sub_pos.2 hy₁))
  have hseg : ∀ i s (u : ℝ), u ∈ Icc 0 ε₀ →
      Θ 1 (linkStrand P.link i s + (0, 0, u)) = S i s + (u / μ) • N i s := by
    intro i s u hu'
    have hmem : Φ 1 (linkStrand P.link i s) ∈
        Prod.fst '' ((linkFigure P.link (fun j => (col₀ j).out) ⊔ F).map (Φ 1)).1 := by
      refine ⟨_, ⟨(linkStrand P.link i (Int.fract s), _, _, _), Or.inl (mem_iUnion.2
        ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, 1, one_pos, 1, one_pos,
          0, rfl⟩), rfl⟩, ?_⟩
      show Φ 1 (linkStrand P.link i (Int.fract s)) = _
      conv_rhs => rw [← Int.fract_add_floor s]
      simpa using congrArg (Φ 1)
        ((periodic_linkStrand P.link i).int_mul ⌊s⌋ (Int.fract s)).symm
    rw [← hD col₀] at hmem
    obtain ⟨_, ⟨z, hz, rfl⟩, hzp⟩ := hmem
    obtain ⟨hzx, hzy⟩ := hbox col₀ z.1 (Or.inl ⟨z, hz, rfl⟩)
    obtain ⟨⟨x₀, y₀, u₀⟩, Z⟩ := z
    have hu : u / μ ∈ Icc 0 (1 - y₁) :=
      ⟨div_nonneg hu'.1 hB.scale_pos.le, (div_le_iff₀ hB.scale_pos).2
        (by linarith [hu'.2.trans (min_le_right ε (μ * (1 - y₁)))])⟩
    have e₁ : Φ 1 (linkStrand P.link i s + (0, 0, u)) =
        boxMap R b μ τ (x₀ + u / μ, y₀, u₀) := by
      rw [hvert i s u ⟨hu'.1, hu'.2.trans (min_le_left _ _)⟩, ← hzp]
      simp only [boxMap, Prod.mk_add_mk, add_zero]
      congr 2
      have := hB.scale_pos.ne'
      field_simp
      ring
    show Θb 1 (Φ 1 (linkStrand P.link i s + (0, 0, u))) = _
    rw [e₁]
    refine (hgerm (x₀ + u / μ, y₀, u₀) ⟨by linarith [hzx.1, hu.1], by linarith [hzx.2, hu.2]⟩
      hzy).self_of_nhds.trans ?_
    show _ = Θ 1 (linkStrand P.link i s) + _
    have h₀ : Θ 1 (linkStrand P.link i s) = stadium (x₀, y₀, u₀) := by
      show Θb 1 (Φ 1 (linkStrand P.link i s)) = _
      rw [← hzp]
      exact (hgerm (x₀, y₀, u₀) ⟨hzx.1, hzx.2.trans hy₁.le⟩ hzy).self_of_nhds
    rw [h₀, stadium_apply, stadium_apply, hN]
    simp [Prod.smul_mk]
  have hd : ∀ i s, fderiv ℝ (Θ 1) (linkStrand P.link i s) (0, 0, 1) = μ⁻¹ • N i s := by
    intro i s
    have h₁ : HasDerivAt (fun u : ℝ => Θ 1 (linkStrand P.link i s + u • (0, 0, 1)))
        (fderiv ℝ (Θ 1) (linkStrand P.link i s) (0, 0, 1)) 0 :=
      (hΘd _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), (1 : ℝ))).const_add _
          |>.congr_deriv (one_smul _ _)) (by simp)
    have h₂ : HasDerivWithinAt (fun u : ℝ => Θ 1 (linkStrand P.link i s + u • (0, 0, 1)))
        (μ⁻¹ • N i s) (Icc 0 ε₀) 0 := by
      have hl : HasDerivAt (fun u : ℝ => S i s + (u / μ) • N i s) (μ⁻¹ • N i s) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).div_const μ).smul_const (N i s)).const_add
          (S i s)).congr_deriv (by simp)
      refine hl.hasDerivWithinAt.congr_of_mem (fun u hu' => ?_)
        (show (0 : ℝ) ∈ Icc 0 ε₀ from ⟨le_rfl, hε₀.le⟩)
      rw [← hseg i s u hu']
      simp [Prod.smul_mk]
    exact (uniqueDiffOn_Icc hε₀ 0 ⟨le_rfl, hε₀.le⟩).eq_deriv _ h₁.hasDerivWithinAt h₂
  have hSc : ∀ i, ContDiff ℝ ∞ (S i) := fun i =>
    (hΘ.contDiff 1).comp (contDiff_linkStrand P.link i)
  have hSd : ∀ i s, deriv (S i) s = fderiv ℝ (Θ 1) (linkStrand P.link i s)
      (deriv (linkStrand P.link i) s) := fun i s =>
    ((hΘd _).hasFDerivAt.comp_hasDerivAt s
      ((contDiff_linkStrand P.link i).differentiable (by simp) s).hasDerivAt).deriv
  have himg : ∀ i s (a b' c : ℝ) {Y : C},
      ((Θ 1 (linkStrand P.link i s),
        fderiv ℝ (Θ 1) (linkStrand P.link i s) ((a * 1) • deriv (linkStrand P.link i) s),
        fderiv ℝ (Θ 1) (linkStrand P.link i s)
          (b' • (0, 0, 1) + c • deriv (linkStrand P.link i) s), Y) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
      (S i s, (a * 1) • deriv (S i) s,
        b' • fderiv ℝ (Θ 1) (linkStrand P.link i s) (0, 0, 1) + c • deriv (S i) s, Y) :=
    fun i s a b' c Y => by rw [map_smul, map_add, map_smul, map_smul, hSd]
  have hlink : ∀ X : Fin P.m → C,
      (linkFigure P.link X).map (Θ 1) = curvesFigure S N X := fun X => by
    refine Prod.ext ?_ (image_empty _)
    show _ '' (⋃ i, _) = ⋃ i, _
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← curveFigure_congr_framing (γ := S i) (ν := N i)
      (ν' := fun s => fderiv ℝ (Θ 1) (linkStrand P.link i s) (0, 0, 1))
      fun s _ => ⟨μ⁻¹, inv_pos.2 hB.scale_pos, 0, by rw [hd, zero_smul, add_zero]⟩]
    ext z
    constructor
    · rintro ⟨_, ⟨s, hs, a, ha, b', hb', c, rfl⟩, rfl⟩
      exact ⟨s, hs, a, ha, b', hb', c, himg i s a b' c⟩
    · rintro ⟨s, hs, a, ha, b', hb', c, rfl⟩
      exact ⟨_, ⟨s, hs, a, ha, b', hb', c, rfl⟩, himg i s a b' c⟩
  have hmapsup : ∀ F' : Figure C, (F' ⊔ F).map (Θ 1) = F'.map (Θ 1) ⊔ F.map (Θ 1) := fun F' =>
    Prod.ext (image_union _ _ _) (image_union _ _ _)
  choose Γ hΓ hval using fun col => exists_closure k hθ.1.2 (hA col) (D col)
  have hΓ' : ∀ col, (Γ col).figure = curvesFigure S N (fun j => (col j).out) ⊔ F.map (Θ 1) :=
    fun col => by rw [hΓ, ← hfig, hmapsup, hlink]
  have hLS : IsLoopSystem S N := by
    refine ⟨hSc, fun i => contDiff_const,
      fun i => ⟨fun s => congrArg (Θ 1) (periodic_linkStrand P.link i s), fun _ => rfl⟩,
      fun i s _ => ?_, fun i j s hs s' hs' e => linkStrand_injective P.link hs hs' (hΘi e),
      fun i s hs => ?_⟩
    · have h := linearIndependent_linkStrand P.link P.isClosedBraidFrom i s
      rw [LinearIndependent.pair_iff] at h ⊢
      intro a c hac
      have h' := h a (c * μ) ((hΘ.bijective_fderiv 1 (linkStrand P.link i s)).1 (by
        rw [map_add, map_smul, map_smul, map_zero, ← hSd, hd, smul_smul,
          mul_inv_cancel_right₀ hB.scale_pos.ne']
        exact hac))
      exact ⟨h'.1, (mul_eq_zero.1 h'.2).resolve_right hB.scale_pos.ne'⟩
    · have hmem : (S i s, (1 * (1 : ℝ)) • deriv (S i) s,
          (1 : ℝ) • N i s + (0 : ℝ) • deriv (S i) s, (col₀ i).out) ∈ (Γ col₀).figure.1 := by
        rw [hΓ']
        exact Or.inl (mem_iUnion.2 ⟨i, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩)
      obtain ⟨r, s', hs', a, -, b', -, c, e⟩ := hmem
      rw [show S i s = (Γ col₀).strand r s' from congrArg Prod.fst e]
      exact (Γ col₀).strand_mem_openCube r s' hs' fun e' he => by
        obtain ⟨top, a', ha', -⟩ := (Γ col₀).free_end _ he
        cases top <;> simp [Boundary.empty] at ha'
  -- the compact set of the graph
  have hσ := P.isSurgeryMap
  have hσ' := hσ
  obtain ⟨hT2, -, -, -, -, hemb, -⟩ := hσ'
  have hFp : ∀ p ∈ Prod.fst '' F.1 ∪ ⋃ q ∈ F.2, range q.1, ∀ c s, p ≠ linkStrand P.link c s := by
    rintro p (⟨z, hz, rfl⟩ | hp)
    · exact hF₁ z hz
    · obtain ⟨q, hq, e, rfl⟩ := mem_iUnion₂.1 hp
      exact hF₂ q hq e
  have hK := isCompact_points hemb hT hFp
  set K := Prod.fst '' F.1 ∪ ⋃ q ∈ F.2, range q.1
  obtain ⟨Tb, δ, σ₀, hδ, hδb, hσ₀, hlk, hline, hagree⟩ :=
    exists_straightTube P.isClosedBraidFrom hσ P.framing (hK.image Skein.ofCoords3.continuous)
      (fun c u ⟨p, hp, e⟩ => hFp p hp c (u / (2 * π)) (by
        rw [linkStrand, mul_div_cancel₀ _ (by positivity), ← e, Skein.coords3_ofCoords3]))
      hε₀
  obtain ⟨Λ, κ, hκ, hκp, hΛ, hrest⟩ :=
    exists_reparametrised hLS (hΓ' col₀) (hK.image (hΘ.contDiff 1).continuous).isClosed
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z.1, Or.inl ⟨z, hz, rfl⟩, rfl⟩)
      (fun i s ⟨p, hp, e⟩ => hFp p hp i s (hΘi e))
      (by
        rintro _ ⟨q, hq, rfl⟩ e i s h
        exact hF₂ q hq e i s (hΘi h))
  set Tb' := Tb.toSphere.mapDiffeo Ξ
  have hσ₁ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb' 0 1 o (σ₀ ∘ Ξ.symm) :=
    isSurgeryMap_comp_symm hσ₀ Ξ hΞo.diffeomorph_symm hΞo Tb' fun i z => rfl
  refine ⟨⟨hθ, fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hD₀,
    inferInstance, P.m, _, Tb', σ₀ ∘ Ξ.symm, Λ, κ, _,
    ⟨hσ₁, hκ, fun i => ⟨(hκp i).1, (hκp i).2.1, δ / μ, div_pos hδ hB.scale_pos, fun s c hc => ?_⟩,
      ?_⟩,
    fun col => ?_, by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul,
      signature_mapDiffeo P Tb hlk Ξ hΞo]⟩
  · show _ = Ξ (Knot.stereoInv (Tb i (2 * π * s, (c : ℂ))))
    rw [(hκp i).2.2.1, (hκp i).2.2.2, hline i _ c hc, ← smul_smul]
    have hu : c * δ ∈ Icc 0 ε₀ :=
      ⟨mul_nonneg hc.1 hδ.le, (mul_le_of_le_one_left hδ.le hc.2).trans hδb⟩
    rw [smul_smul, ← mul_div_assoc, ← hseg i s (c * δ) hu, ← hΞ, CGP.sphereChart_eq_stereoInv]
    congr 2
    ext j
    fin_cases j <;> simp [linkStrand, Skein.ofCoords3_apply, Knot.coords3_apply]
  · rw [hrest, hT]
    refine (Figure.image_map_of_eventuallyEq F (fun z _ => hΘd _) (fun z hz => ?_)
      (fun z hz => ?_) fun q hq e => ?_).symm
    · refine MDifferentiableAt.comp (I' := 𝓡 3)
        (M' := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _ ?_ ?_
      · obtain ⟨-, -, -, -, -, -, hgs, -⟩ := hσ₁
        have hy : CGP.sphereChart (Θ 1 z.1) ∈ (P.link.toSphere.mapDiffeo Ξ).complement := by
          simp only [Knot.Link.mem_complement]
          intro c u e
          rw [← hΞ] at e
          have e' := (Knot.stereoInv_injective ((Ξ.injective e).trans
            (CGP.sphereChart_eq_stereoInv _)) : P.link c u = _)
          refine hF₁ z hz c (u / (2 * π)) ?_
          rw [linkStrand, mul_div_cancel₀ _ (by positivity), e', Skein.coords3_ofCoords3]
        exact (contMDiffAt_subtype_iff.1 (hgs ⟨_, hy⟩)).mdifferentiableAt (by simp)
      · rw [funext CGP.sphereChart_eq_stereoInv]
        exact (contMDiff_stereoInv_ofCoords3 _).mdifferentiableAt (by simp)
    · have hev := Skein.ofCoords3.continuous.continuousAt.eventually
        (hagree _ ⟨z.1, Or.inl ⟨z, hz, rfl⟩, rfl⟩)
      filter_upwards [hev] with p hp
      simp only [Function.comp_apply, ← hΞ, Ξ.symm_apply_apply, CGP.sphereChart_eq_stereoInv]
      exact hp
    · simp only [Function.comp_apply, ← hΞ, Ξ.symm_apply_apply, CGP.sphereChart_eq_stereoInv]
      exact (hagree _ ⟨q.1 e, Or.inr (mem_iUnion₂.2 ⟨q, hq, e, rfl⟩), rfl⟩).self_of_nhds
  · obtain ⟨E, hE, hEv⟩ := exists_isPresentedBy_value hθ.1.2 (Λ := Γ col)
      (c := TensorCat.endScalar k
        (TensorCat.ribbonTrace θ ((D col).presentedVal hθ.1.2 (hA col) (hA col)))) (by
        rw [hval col]
        conv_lhs => rw [← TensorCat.endScalar_smul_id_eq hu
          (TensorCat.ribbonTrace θ ((D col).presentedVal hθ.1.2 (hA col) (hA col)))]
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, eqToHom_trans, eqToHom_refl])
    refine ⟨Γ col, E, ⟨?_, ?_⟩, hE, hEv⟩
    · rw [hΛ, hΓ', hΓ']
      rfl
    · rw [hΛ, hΓ', hΓ']
      have hrange : ∀ i, Λ.strand (κ i) = S i := fun i => (hκp i).2.2.1
      have hoff : ∀ z ∈ (F.map (Θ 1)).1, ∀ i s, z.1 ≠ S i s := by
        rintro _ ⟨z, hz, rfl⟩ i s e
        exact hF₁ z hz i s (hΘi e)
      simp only [hrange]
      ext z
      constructor
      · rintro (hz | hz)
        · obtain ⟨i, s, hs, a, ha, b', hb', c, rfl⟩ := mem_iUnion.1 hz
          exact ⟨(col₀ i).out, Or.inl (mem_iUnion.2 ⟨i, s, hs, a, ha, b', hb', c, rfl⟩),
            Or.inr ⟨i, s, hs, rfl, rfl⟩⟩
        · exact ⟨z.2.2.2, Or.inr hz, Or.inl ⟨fun i s _ => hoff z hz i s, rfl⟩⟩
      · rintro ⟨X', hX | hX, hc⟩
        · obtain ⟨i, s, hs, a, ha, b', hb', c, e⟩ := mem_iUnion.1 hX
          have e₁ : z.1 = S i s := congrArg Prod.fst e
          rcases hc with ⟨hne, -⟩ | ⟨j, s', hs', hp, hV⟩
          · exact absurd e₁ (hne i s hs)
          · obtain rfl := (hLS.injective i j s hs s' hs' (e₁.symm.trans hp)).1
            refine Or.inl (mem_iUnion.2 ⟨i, s, hs, a, ha, b', hb', c, ?_⟩)
            exact Prod.ext e₁ (Prod.ext (congrArg (fun p => p.2.1) e :)
              (Prod.ext (congrArg (fun p => p.2.2.1) e :) hV))
        · rcases hc with ⟨-, hV⟩ | ⟨j, s', hs', hp, -⟩
          · subst hV
            exact Or.inr hX
          · exact absurd hp (hoff _ hX j s')

end Value

end DefectTQFT.SurgeryHQFT.OpenBook

end
