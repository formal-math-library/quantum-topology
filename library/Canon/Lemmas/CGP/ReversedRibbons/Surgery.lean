/-
The surgery invariant of a ribbon graph of a 3-manifold with all its ribbons reversed.
-/
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.CGP.ReversedRibbons.Back
import Canon.Lemmas.CGP.ReversedRibbons.Value
import Canon.Lemmas.Checks.RibbonGraph.Meridian.Reversed
import Canon.Lemmas.Kirby.SlideLink
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# The surgery invariant of a ribbon graph with reversed ribbons

All ribbons of a ribbon graph in a 3-manifold can be reversed.  The edges of the reversed graph are
those of the graph, and its meridians are those of the graph, run backwards.  The surgery invariant
of a graph and of a class `ω` has the same values as that of the reversed graph and of the class
`-ω`, when each colour `V` is replaced by a module whose dual is the twist of `V` by the Cartan
involution.

## Main definitions

* `CGP.ReversedRibbons.IsReversed`: a ribbon graph of a manifold with all its ribbons reversed.
* `CGP.ReversedRibbons.AreOpposite`: opposite classes, with one value on a loop and on the loop run
  backwards.

## Main results

* `CGP.ReversedRibbons.IsReversed.isSurgeryValue_iff`: the surgery invariant of a reversed graph.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace CGP.ReversedRibbons

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D] [BraidedCategory D]
  {θD : 𝟭 D ≅ 𝟭 D} (hθD : TensorCat.IsRibbon θD) (F : C ⥤ D) [F.Monoidal] {c : C → D}
  (ι : ∀ V, F.obj V ≅ (c V)ᘁ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The ribbon graph `T'` of the manifold is the ribbon graph `T` with all its ribbons reversed and
with the colours `c V`. -/
def IsReversed (T : InManifold C o) (T' : InManifold D o) : Prop :=
  ∃ P : InManifold.Drawing C o, P.graph = T ∧ (reverseDrawing hθD F ι P).graph = T'

/-- All ribbons of a ribbon graph can be reversed. -/
theorem exists_isReversed [Nonempty M] (T : InManifold C o) :
    ∃ T' : InManifold D o, IsReversed hθD F ι T T' :=
  let ⟨P, hP⟩ := T.exists_graph_eq
  ⟨_, P, hP, rfl⟩

variable {hθD F ι} {T : InManifold C o} {T' : InManifold D o}

/-- A reversed graph has the same points. -/
theorem IsReversed.support_eq (h : IsReversed hθD F ι T T') : T'.support = T.support := by
  obtain ⟨P, rfl, rfl⟩ := h
  rw [P.support_graph, (reverseDrawing hθD F ι P).support_graph]
  exact congrArg (P.chart '' ·) (support_reverse hθD F ι)

/-- The ribbons of a reversed graph. -/
theorem IsReversed.strands_eq (h : IsReversed hθD F ι T T') :
    T'.strands = (fun z => ⟨z.1, -z.2.1, z.2.2.1, c z.2.2.2⟩) '' T.strands := by
  obtain ⟨P, rfl, rfl⟩ := h
  refine (congrArg Prod.fst (figure_graph_eq (reverseDrawing hθD F ι P))).trans
    ((image_partFigure_reverse_fst hθD F ι).trans ?_)
  exact congrArg _ (congrArg Prod.fst (figure_graph_eq P)).symm

/-- The edges of a reversed graph. -/
theorem IsReversed.isEdge_iff [T2Space M] (h : IsReversed hθD F ι T T') {e : Set M} {X : D} :
    T'.IsEdge e X ↔ ∃ V, T.IsEdge e V ∧ c V = X := by
  obtain ⟨P, rfl, rfl⟩ := h
  simp only [InManifold.Drawing.isEdge_iff]
  have key (ρ : Fin P.diagram.graph.ribbons) : (reverseDrawing hθD F ι P).edge ρ = P.edge ρ :=
    congrArg (P.chart '' ·) (image_strand_reverse hθD F ι ρ)
  constructor
  · rintro ⟨ρ, he, rfl⟩
    exact ⟨_, ⟨ρ, (key ρ).symm.trans he, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨ρ, he, rfl⟩, rfl⟩
    exact ⟨ρ, (key ρ).trans he, rfl⟩

/-- The colours of the coupons of a reversed diagram are isomorphic to the images under the
functor. -/
theorem nonempty_arrow_reverse_iso (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (k : Fin Λ.graph.coupons) :
    Nonempty (Arrow.mk ((reverse hθD F ι Λ).colouring.coupon k) ≅
      F.mapArrow.obj (Arrow.mk (Λ.colouring.coupon k))) := by
  have h {X Y : FreeMonoidalCategory (C × Bool)}
      (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
      Nonempty (Arrow.mk (turnHom hθD F ι f) ≅ F.mapArrow.obj (Arrow.mk f)) := by
    have e : (rowIso hθD F ι X).inv ≫ F.map f = turnHom hθD F ι f ≫ (rowIso hθD F ι Y).inv := by
      simp [turnHom]
    exact ⟨Arrow.isoMk (rowIso hθD F ι X).symm (rowIso hθD F ι Y).symm e⟩
  exact ⟨eqToIso (arrow_reverseColouring hθD F ι _ _ _) ≪≫ (h _).some ≪≫
    F.mapArrow.mapIso (eqToIso (arrow_eqToHom_conj _ _ _))⟩

/-- The coupons of a graph are those of the reversed graph, with the images of their colours under
the functor, up to isomorphisms. -/
theorem IsReversed.exists_mem_coupons_reversed (h : IsReversed hθD F ι T T')
    {w : (unitSquare → M) × Arrow C} (hw : w ∈ T.coupons) :
    ∃ f : Arrow D, (w.1, f) ∈ T'.coupons ∧ Nonempty (f ≅ F.mapArrow.obj w.2) := by
  obtain ⟨P, rfl, rfl⟩ := h
  obtain ⟨_, ⟨k, rfl⟩, hf, hs⟩ := (congrArg Prod.snd (figure_graph_eq P)).le hw
  rw [hf]
  exact ⟨_, (congrArg Prod.snd (figure_graph_eq (reverseDrawing hθD F ι P))).ge
    ⟨_, ⟨k, rfl⟩, rfl, hs⟩, nonempty_arrow_reverse_iso _ k⟩

/-- The coupons of a reversed graph are those of the graph. -/
theorem IsReversed.exists_mem_coupons (h : IsReversed hθD F ι T T')
    {w : (unitSquare → M) × Arrow D} (hw : w ∈ T'.coupons) :
    ∃ f : Arrow C, (w.1, f) ∈ T.coupons ∧ Nonempty (w.2 ≅ F.mapArrow.obj f) := by
  obtain ⟨P, rfl, rfl⟩ := h
  obtain ⟨_, ⟨k, rfl⟩, hf, hs⟩ :=
    (congrArg Prod.snd (figure_graph_eq (reverseDrawing hθD F ι P))).le hw
  rw [hf]
  exact ⟨_, (congrArg Prod.snd (figure_graph_eq P)).ge ⟨_, ⟨k, rfl⟩, rfl, hs⟩,
    nonempty_arrow_reverse_iso P.diagram k⟩

/-- At the points of an edge a graph has the colour of the edge. -/
theorem colour_eq_of_mem_edge {e : Set M} {X Y : C} (he : T.IsEdge e X) {x : M}
    (hx : x ∈ e) {τ ν : TangentSpace I x}
    (hz : (⟨x, τ, ν, Y⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) :
    Y = X := by
  obtain ⟨P, ρ, rfl, rfl, rfl⟩ := he
  obtain ⟨σ, hσ, h⟩ := P.exists_mem_edge_of_mem_strands hz
  obtain rfl := P.eq_of_mem_edge hσ hx
  exact h

end Graph

section Link

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {F : C ⥤ C} [F.Monoidal]
  {c : C → C} {ι : ∀ V, F.obj V ≅ (c V)ᘁ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T T' : InManifold C o}

/-- The meridians of a reversed graph are the meridians of the graph, run backwards. -/
theorem IsReversed.isMeridian_iff [T2Space M] (h : IsReversed hθ F ι T T') {e : Set M}
    {μ : C(Circle, ↥(T.support)ᶜ)} {μ' : C(Circle, ↥(T'.support)ᶜ)}
    (hμ : ∀ z, (μ' z : M) = μ z⁻¹) : T'.IsMeridian e μ' ↔ T.IsMeridian e μ := by
  refine ⟨fun hm => Checks.RibbonGraph.isMeridian_of_reversed h.support_eq.symm
    (fun x hx τ ν X hX hz => ?_) hm fun z => by rw [hμ, inv_inv], fun hm =>
    Checks.RibbonGraph.isMeridian_of_reversed h.support_eq (fun x hx τ ν X hX hz =>
      ⟨ν, c X, h.isEdge_iff.2 ⟨X, hX, rfl⟩, h.strands_eq.ge (mem_image_of_mem _ hz)⟩) hm hμ⟩
  obtain ⟨V, hV, rfl⟩ := h.isEdge_iff.1 hX
  rw [h.strands_eq] at hz
  obtain ⟨⟨y, τ', ν', W⟩, hy, e⟩ := hz
  obtain rfl : y = x := congrArg Sigma.fst e
  have e' : (-τ', ν', c W) = (τ, ν, c V) := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : -τ' = τ := congrArg Prod.fst e'
  obtain rfl := colour_eq_of_mem_edge hV hx hy
  exact ⟨ν', W, hV, by rwa [neg_neg]⟩

end Link

/-- The meridian discs of a reversed ribbon have the opposite orientation. -/
theorem isMeridianDisc_of_reverseWith {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [RightRigidCategory D] {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {K : (reverseGraph Λ.graph).Colouring D} {ρ : Fin Λ.graph.ribbons} {p a b : ℝ × ℝ × ℝ}
    (h : (reverseWith Λ K).IsMeridianDisc ρ p a b) : Λ.IsMeridianDisc ρ p a (-b) := by
  obtain ⟨s, hs, hp, hd, hdet⟩ := h
  refine ⟨flipParam (Λ.graph.annular ρ) s, ?_, hp, fun x y hxy hm => ?_, ?_⟩
  · cases Λ.graph.annular ρ
    · rwa [flipParam_false]
    · rw [flipParam_true]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have e : (reverseWith Λ K).support = Λ.support :=
      congrArg₂ (· ∪ ·) (iUnion_congr fun r => image_strand_reverseWith K r) rfl
    rw [smul_neg, ← neg_smul, ← e] at hm
    exact (hd x (-y) (by rwa [neg_sq]) hm).imp_right neg_eq_zero.1
  · have e := congrArg (fun z => z.2.1) (strandPoint_reverseWith K ρ s 1 0 0)
    simp only [one_mul] at e
    rw [e, ← neg_one_smul ℝ (outward (Λ.graph.dir ρ) • _), det3_smul_right, neg_one_mul,
      ← det3_neg_middle] at hdet
    exact hdet

section Opposite

variable {M : Type*} [TopologicalSpace M] {A B : Set M} {G : Type*} [AddCommGroup G]
  {w : singularCohomologyB ℤ ↥A G 1} {w' : singularCohomologyB ℤ ↥B G 1}

variable (w w') in
/-- The classes `w` and `w'` have the same values on loops that are run in opposite directions. -/
def AreOpposite : Prop :=
  ∀ (μ : C(Circle, ↥A)) (μ' : C(Circle, ↥B)), (∀ z, (μ' z : M) = μ z⁻¹) →
    singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ') w' =
      singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w

/-- Being opposite is symmetric. -/
theorem AreOpposite.symm (h : AreOpposite w w') : AreOpposite w' w := fun μ μ' hμ =>
  (h μ' μ fun z => by rw [hμ, inv_inv]).symm

/-- A class is opposite to its restriction with the opposite sign. -/
theorem areOpposite_neg_map {j : C(↥B, ↥A)} (hj : ∀ y, (j y : M) = y) :
    AreOpposite w (-singularCohomologyB.map ℤ G 1 j w) := by
  intro μ μ' hμ
  rw [map_neg, singularCohomologyB.evalLoop_map, ← neg_neg (singularCohomologyB.evalLoop ℤ G
    (FundamentalGroup.circleLoop μ) w), ← Checks.RibbonGraph.evalLoop_inv (μ' := j.comp μ') w
      fun z => Subtype.ext ((hj _).trans (hμ z))]
  rfl

/-- A loop run backwards. -/
theorem exists_inverse_loop (h : A ⊆ B) (μ : C(Circle, ↥A)) :
    ∃ μ' : C(Circle, ↥B), ∀ z, (μ' z : M) = μ z⁻¹ :=
  ⟨⟨fun z => ⟨μ z⁻¹, h (μ z⁻¹).2⟩, by fun_prop⟩, fun _ => rfl⟩

end Opposite

section Presentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {F : C ⥤ C} [F.Monoidal]
  {c : C → C} {ι : ∀ V, F.obj V ≅ (c V)ᘁ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T T' : InManifold C o}
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}

/-- A surgery presentation of a graph, with all its ribbons reversed. -/
theorem IsReversed.isSurgeryPresentation (h : IsReversed hθ F ι T T')
    (hP : IsSurgeryPresentation Tb φ Λ κ T) :
    IsSurgeryPresentation Tb.rev φ (reverse hθ F ι Λ) κ T' := by
  obtain ⟨P, rfl, rfl⟩ := h
  exact isSurgeryPresentation_reverse hθ F ι hP

omit [BraidedCategory C] in
/-- The colouring of a surgery presentation with reversed ribbons and new colours, for the opposite
class. -/
theorem isPresentationColouring_reverseWith {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [RightRigidCategory D] {T' : InManifold D o} {G : Type*} [AddCommGroup G]
    (hs : T'.support = T.support) {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1} (hw : AreOpposite w w')
    {g : Fin Λ.graph.ribbons → G} (hP : IsPresentationColouring Tb φ Λ κ T w g)
    {L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Tb' : Knot.Tube L'} {K : (reverseGraph Λ.graph).Colouring D}
    (h : IsSurgeryPresentation Tb' φ (reverseWith Λ K) κ T') :
    IsPresentationColouring Tb' φ (reverseWith Λ K) κ T' w' g := by
  refine ⟨h, fun ρ p a b hd μ' hμ' => ?_⟩
  obtain ⟨μ, hμ⟩ := exists_inverse_loop (compl_subset_compl.2 hs.ge) μ'
  rw [hw μ μ' fun z => by rw [hμ, inv_inv]]
  refine hP.2 ρ p a (-b) (isMeridianDisc_of_reverseWith hd) μ fun z => (hμ z).trans ?_
  rw [hμ', Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, neg_smul, smul_neg]

omit [BraidedCategory C] in
/-- The components of the link of a computable surgery presentation have classes that are not
integral. -/
theorem ne_intCast_of_isComputablePresentation
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputablePresentation T w Tb φ Λ κ g) {α : Fin n → ℂ}
    (hα : ∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) (i : Fin n) (k : ℤ) :
    α i ≠ k := by
  intro e
  obtain ⟨-, hg⟩ | ⟨rfl, -⟩ := h.2
  · exact hg i k (by rw [← hα i, e])
  · exact i.elim0

/-- The linking matrix of a reversed framed link. -/
theorem linkingMatrix_rev (Tb : Knot.Tube L) :
    L.reverse.linkingMatrix (fun i => (Tb.rev.corePair i).sphereLinkingNumber 0 1) =
      L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1 := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · rw [Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self,
      Knot.Tube.corePair_rev, Knot.Link.sphereLinkingNumber_reverse]
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij, Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
      Knot.Link.sphereLinkingNumber_reverse]

end Presentation

section Value

open QuantumGroup UnrolledSl2 WeightModuleB

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- Isomorphic modules have the same degree. -/
theorem hasDegree_of_iso {V W : WeightModuleB r} (e : V ≅ W) {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : hasDegree r g W) : hasDegree r g V := by
  intro μ hμ
  obtain ⟨x, hx, h0⟩ := hμ.exists_hasEigenvector
  refine h μ (Module.End.hasEigenvalue_of_hasEigenvector (x := e.hom.hom.1 x)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => h0 ?_⟩)
  · refine (LinearMap.congr_fun (e.hom.hom.2 H) x).symm.trans ?_
    rw [LinearMap.comp_apply, Module.End.mem_eigenspace_iff.1 hx, map_smul]
  · have h1 := LinearMap.congr_fun (congrArg (fun f : V ⟶ V => f.hom.1) e.hom_inv_id) x
    exact h1.symm.trans ((congrArg e.inv.hom.1 h).trans (map_zero _))

omit [NeZero r] in
/-- The twist of a module by the Cartan involution has the opposite degree. -/
theorem hasDegree_cartan_iff {V : WeightModuleB r} {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    hasDegree r g ((cartan r).obj V) ↔ hasDegree r (-g) V := by
  have h (μ : ℂ) : Module.End.HasEigenvalue (((cartan r).obj V).obj.ρ H) μ ↔
      Module.End.HasEigenvalue (V.obj.ρ H) (-μ) := by
    have h1 (f : Module.End ℂ V.obj.V) : (-f).HasEigenvalue μ ↔ f.HasEigenvalue (-μ) :=
      not_congr (Eq.congr_left (Submodule.ext fun x => by simp [neg_eq_iff_eq_neg]))
    exact (iff_of_eq (congrArg (fun f : Module.End ℂ V.obj.V => f.HasEigenvalue μ)
      (cartanTwist_H r V.obj))).trans (h1 _)
  refine ⟨fun hV μ hμ => ?_, fun hV μ hμ => ?_⟩
  · rw [← hV (-μ) ((h _).2 (by rwa [neg_neg]))]
    simp
  · rw [← neg_neg g, ← hV (-μ) ((h μ).1 hμ)]
    simp

/-- A colour whose dual is the twist of `V` by the Cartan involution has the degree of `V`. -/
theorem hasDegree_colour_iff {V W : WeightModuleB r} (i : (cartan r).obj V ≅ Wᘁ)
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} : hasDegree r g W ↔ hasDegree r g V := by
  have h1 : hasDegree r (-g) (Wᘁ : WeightModuleB r) ↔ hasDegree r g V := by
    have h2 := hasDegree_cartan_iff (V := V) (g := -g)
    rw [neg_neg] at h2
    exact ⟨fun h => h2.1 (hasDegree_of_iso i h), fun h => hasDegree_of_iso i.symm (h2.2 h)⟩
  refine ⟨fun h => h1.1 (hasDegree_dual h), fun h => ?_⟩
  have h2 := hasDegree_dual (h1.2 h)
  rw [neg_neg] at h2
  refine hasDegree_of_iso ?_ h2
  exact rightDualIso (X := (Wᘁ : WeightModuleB r)) (RibbonDiagramB.objDualRowPairing (isRibbon_twist r)
    (FreeMonoidalCategory.of (W, false))) inferInstance

variable {c : WeightModuleB r → WeightModuleB r} {ι : ∀ V, (cartan r).obj V ≅ (c V)ᘁ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T T' : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- A graph is compatible with a class when the reversed graph is compatible with the opposite
class. -/
theorem IsReversed.isCompatible_iff [T2Space M]
    (h : IsReversed (isRibbon_twist r) (cartan r) ι T T') (hw : AreOpposite w w') :
    IsCompatible r T' w' ↔ IsCompatible r T w := by
  refine ⟨fun hT e X he μ hμ => ?_, fun hT e X he μ' hμ' => ?_⟩
  · obtain ⟨μ', h1⟩ := exists_inverse_loop (compl_subset_compl.2 h.support_eq.le) μ
    rw [← hw μ μ' h1]
    exact (hasDegree_colour_iff (ι X)).1
      (hT e _ (h.isEdge_iff.2 ⟨X, he, rfl⟩) μ' ((h.isMeridian_iff h1).2 hμ))
  · obtain ⟨μ, h1⟩ := exists_inverse_loop (compl_subset_compl.2 h.support_eq.ge) μ'
    have h2 (z) : (μ' z : M) = μ z⁻¹ := by rw [h1, inv_inv]
    obtain ⟨V, hV, rfl⟩ := h.isEdge_iff.1 he
    rw [hw μ μ' h2]
    exact (hasDegree_colour_iff (ι V)).2 (hT e V hV μ ((h.isMeridian_iff h2).1 hμ'))

/-- The surgery invariant of a ribbon graph has the same values as that of the reversed graph, for
opposite classes. -/
theorem IsReversed.isSurgeryValue_iff_of_areOpposite (hc : ∀ V, IsSelfDual V → c V = V)
    (h : IsReversed (isRibbon_twist r) (cartan r) ι T T') (hw : AreOpposite w w') {x : ℂ} :
    IsSurgeryValue r T' w' x ↔ IsSurgeryValue r T w x := by
  constructor
  · rintro ⟨h4, hT, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, ⟨hr, v, hv, rfl⟩, rfl⟩
    have : T2Space M := hP.1.1.1.1
    obtain ⟨K, hK⟩ : ∃ K : (Fin n → WeightModuleB r) →
        (reverseGraph Λ.graph).Colouring (WeightModuleB r),
        ∀ W, IsSurgeryPresentation Tb.rev φ (reverseWith Λ (K W)) κ T ∧
        Λ.IsRecolouring κ (fun i => c (W i))
          (reverse (isRibbon_twist r) (cartan r) ι (reverseWith Λ (K W))) ∧
        ∀ W', (reverseWith Λ (K W)).IsRecolouring κ W' (reverseWith Λ (K W')) := by
      obtain ⟨P, rfl, rfl⟩ := h
      exact exists_isSurgeryPresentation_reverseWith _ _ ι hP.1.1
    obtain ⟨h1, h2, h3⟩ := hK fun _ => 𝟙_ _
    refine ⟨h4, (h.isCompatible_iff hw).1 hT, n, L.reverse, Tb.rev, φ,
      reverseWith Λ (K fun _ => 𝟙_ _), κ, g, α, _,
      ⟨isPresentationColouring_reverseWith h.support_eq.symm hw.symm hP.1 h1,
        hP.2.imp id fun hp => ⟨hp.1, ?_⟩⟩, hα,
      ⟨hr, v, fun W hW => ⟨reverseWith Λ (K W), h3 W, ?_⟩, rfl⟩, by rw [linkingMatrix_rev]⟩
    · -- the colour of a ribbon of the reversed graph is projective
      obtain ⟨rfl, ρ, hρ⟩ := hp
      obtain ⟨z, hz, hzρ⟩ : ∃ z ∈ Λ.figure.1, z.2.2.2 = Λ.colouring.ribbon ρ :=
        ⟨_, ⟨ρ, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
      obtain ⟨ρ', s, hs, a, ha, b, hb, e, rfl⟩ :=
        h2.2.ge ⟨z.2.2.2, hz, Or.inl ⟨fun i => i.elim0, rfl⟩⟩
      exact ⟨ρ', projective_of_colour (ι _)
        ((congrArg (fun V : WeightModuleB r => Projective V) hzρ).mpr hρ)⟩
    · -- the values for the colours `W` of the link
      obtain ⟨Λ', hΛ', hval⟩ := hv W hW
      have h5 := (hK W).2.1
      rw [colour_eq_of_mem_support hc (ne_intCast_of_isComputablePresentation hP hα) hW] at h5
      exact isRenormalizedValue_of_reverse ι (hval.of_isDeformableTo
        (Diagram.isDeformableTo_of_figure_eq
          (Prod.ext (hΛ'.2.trans h5.2.symm) (hΛ'.1.trans h5.1.symm))))
  · rintro ⟨h4, hT, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, rfl⟩
    have : T2Space M := hP.1.1.1.1
    refine ⟨h4, (h.isCompatible_iff hw).2 hT, n, L.reverse, Tb.rev, φ,
      reverse (isRibbon_twist r) (cartan r) ι Λ, κ, g, α, v,
      ⟨isPresentationColouring_reverseWith h.support_eq hw hP.1 (h.isSurgeryPresentation hP.1.1),
        hP.2.imp id fun hp => ⟨hp.1, ?_⟩⟩, hα,
      isKirbyColouredValue_reverse ι hc (fun i => (hP.1.1.2.2.1 i).1)
        (ne_intCast_of_isComputablePresentation hP hα) hv, by rw [linkingMatrix_rev]⟩
    obtain ⟨ρ, hρ⟩ := hp.2
    exact ⟨ρ, Checks.RibbonDiagram.mem_of_rightDual_mem (I := isProjective (WeightModuleB r))
      ModifiedTrace.isIdeal_isProjective (Projective.of_iso (ι _) (projective_cartan hρ))⟩

/-- **The surgery invariant of a ribbon graph has the same values as that of the reversed graph**,
for opposite classes. -/
theorem IsReversed.isSurgeryValue_iff (hc : ∀ V, IsSelfDual V → c V = V)
    (h : IsReversed (isRibbon_twist r) (cartan r) ι T T') {j : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ)}
    (hj : ∀ y, (j y : M) = y) {x : ℂ} :
    IsSurgeryValue r T'
        (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j w) x ↔
      IsSurgeryValue r T w x :=
  h.isSurgeryValue_iff_of_areOpposite hc (areOpposite_neg_map hj)

end Value

end CGP.ReversedRibbons
