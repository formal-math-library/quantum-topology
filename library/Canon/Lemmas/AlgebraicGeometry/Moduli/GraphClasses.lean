/-
The action of an R-matrix as a sum over isomorphism classes of stable graphs.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.GraphIso
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Integral
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Action
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.EdgeSeries

/-!
# Givental's action as a sum over isomorphism classes

The push-forward of the class of a stable graph depends only on its isomorphism class.  So the sum
over numbered graphs in the action of an `R`-matrix is the sum over isomorphism classes, weighted by
`1 / |Aut Γ|`.

Route: an isomorphism moves the curves at the vertices and renumbers their marked points.

## Main definitions

* `StableGraph.Iso.vertexMap`, `StableGraph.Iso.spaceMap`: the spaces of the vertices.

## Main results

* `ModuliIntersectionData.IsDeligneMumford.isRMatrixAction_iff_sum_classes`: the two sums.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
  Function Set
open scoped Manifold

noncomputable section

namespace StableGraph.Iso

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

variable {g n : ℕ} {Γ Δ : StableGraph g n} (φ : Γ.Iso Δ)

/-- The bijection of the legs and half-edges. -/
def slot : Γ.Slot ≃ Δ.Slot where
  toFun := Sum.map id fun h => (φ.edge h.1, xor (φ.isReversed h.1) h.2)
  invFun := Sum.map id fun h => (φ.edge.symm h.1, xor (φ.isReversed (φ.edge.symm h.1)) h.2)
  left_inv s := by rcases s with l | ⟨e, b⟩ <;> simp
  right_inv s := by rcases s with l | ⟨e, b⟩ <;> simp

/-- Slots go to slots at the image of their vertex. -/
theorem slotVertex_slot (s : Γ.Slot) : Δ.slotVertex (φ.slot s) = φ.vertex (Γ.slotVertex s) := by
  rcases s with l | ⟨e, b⟩
  · exact φ.legVertex_eq l
  · exact φ.endVertex_edge e b

/-- The places of the slots at a vertex. -/
theorem exists_place (v : Fin Γ.numVertices) :
    ∃ θ : Fin (Γ.valence v) ≃ Fin (Δ.valence (φ.vertex v)),
      ∀ i, Δ.slot (φ.vertex v) (θ i) = φ.slot (Γ.slot v i) := by
  have h : ∀ i, ∃ j, Δ.slot (φ.vertex v) j = φ.slot (Γ.slot v i) := fun i => by
    obtain ⟨⟨w, j⟩, hj⟩ := (bijective_slot Δ).2 (φ.slot (Γ.slot v i))
    dsimp only at hj
    have hw := φ.slotVertex_slot (Γ.slot v i)
    rw [← hj, StableMappingClass.Moduli.slotVertex_slot,
      StableMappingClass.Moduli.slotVertex_slot] at hw
    subst hw
    exact ⟨j, hj⟩
  choose θ hθ using h
  refine ⟨Equiv.ofBijective θ ⟨fun i j hij => ?_, fun j => ?_⟩, hθ⟩
  · have := φ.slot.injective ((hθ i).symm.trans ((congrArg _ hij).trans (hθ j)))
    exact eq_of_heq (Sigma.mk.inj_iff.1 ((bijective_slot Γ).1 (a₁ := ⟨v, i⟩) (a₂ := ⟨v, j⟩) this)).2
  · obtain ⟨⟨w, i⟩, hi⟩ := (bijective_slot Γ).2 (φ.slot.symm (Δ.slot (φ.vertex v) j))
    dsimp only at hi
    rw [Equiv.eq_symm_apply] at hi
    have hw := φ.slotVertex_slot (Γ.slot w i)
    rw [hi, StableMappingClass.Moduli.slotVertex_slot,
      StableMappingClass.Moduli.slotVertex_slot] at hw
    obtain rfl := φ.vertex.injective hw
    exact ⟨i, eq_of_heq (Sigma.mk.inj_iff.1 ((bijective_slot Δ).1
      (a₁ := ⟨_, θ i⟩) (a₂ := ⟨_, j⟩) ((hθ i).trans hi))).2⟩

/-- The place at the image of a vertex of a leg or half-edge at the vertex. -/
def place (v : Fin Γ.numVertices) : Fin (Γ.valence v) ≃ Fin (Δ.valence (φ.vertex v)) :=
  (φ.exists_place v).choose

/-- The slot at the place. -/
theorem slot_place (v : Fin Γ.numVertices) (i : Fin (Γ.valence v)) :
    Δ.slot (φ.vertex v) (φ.place v i) = φ.slot (Γ.slot v i) :=
  (φ.exists_place v).choose_spec i

/-- The valences agree. -/
theorem valence_vertex (v : Fin Γ.numVertices) : Δ.valence (φ.vertex v) = Γ.valence v := by
  simpa using (Fintype.card_congr (φ.place v)).symm

variable (M : ModuliIntersectionData.{1})

/-- The space of the image of a vertex as that of the vertex: the point at the place of a slot gets
the number of the slot. -/
def vertexMap (v : Fin Γ.numVertices) :
    C(M.space (Δ.genus (φ.vertex v)) (Δ.valence (φ.vertex v)), M.space (Γ.genus v) (Γ.valence v)) :=
  (M.relabel ((finCongr (φ.valence_vertex v).symm).trans (φ.place v).symm)).hom.comp
    (Cut.Part.castMap M (φ.genus_vertex v) (φ.valence_vertex v))

/-- The spaces of the vertices. -/
def spaceMap :
    C((∀ w, M.space (Δ.genus w) (Δ.valence w)), ∀ v, M.space (Γ.genus v) (Γ.valence v)) where
  toFun x v := φ.vertexMap M v (x (φ.vertex v))
  continuous_toFun :=
    continuous_pi fun _ => (ContinuousMap.continuous _).comp (continuous_apply _)

variable {M} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}

/-- The vertex map puts the points of a presentation at the places. -/
theorem presentedAt_vertexMap (he : IsGluingHomeomorph M e) {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] (v : Fin Γ.numVertices)
    {x : M.space (Δ.genus (φ.vertex v)) (Δ.valence (φ.vertex v))} {P : Set (Sym2 X)}
    {a : Fin (Δ.valence (φ.vertex v)) → X} (hx : IsPresentedAt M e x P a) :
    IsPresentedAt M e (φ.vertexMap M v x) P fun i => a (φ.place v i) := by
  obtain ⟨C, hC, hCp⟩ := he.presentedAt_relabel
    (hx.castMap (φ.genus_vertex v) (φ.valence_vertex v))
    ((finCongr (φ.valence_vertex v).symm).trans (φ.place v).symm)
  exact ⟨C, hC, by simpa [Function.comp_def] using hCp⟩

/-- The point of a slot lies over the point of its image. -/
theorem place_slotPoint (s : Γ.Slot) :
    (⟨φ.vertex (Cut.slotPoint Γ s).1, φ.place (Cut.slotPoint Γ s).1 (Cut.slotPoint Γ s).2⟩ :
      Σ w, Fin (Δ.valence w)) = Cut.slotPoint Δ (φ.slot s) :=
  (bijective_slot Δ).1 (by simp only [slot_place, Cut.slot_slotPoint])

/-- **Isomorphic graphs have the same gluing map.** -/
theorem glueGraph_spaceMap (hM : M.IsDeligneMumford) (x : ∀ w, M.space (Δ.genus w) (Δ.valence w)) :
    M.glueGraph Γ (φ.spaceMap M x) = M.glueGraph Δ x := by
  obtain ⟨e, he⟩ := exists_isGluingHomeomorph M hM
  choose Cs hCs using fun w => exists_isPresentedAt (M := M) (e := e) (x w)
  have hΔ := he.presentedAt_glueGraph Δ hCs
  have hΓ := he.presentedAt_glueGraph Γ fun v => φ.presentedAt_vertexMap he v (hCs (φ.vertex v))
  let X : Fin Δ.numVertices → Type := fun w => (Cs w).carrier
  have hb : Bijective fun p : Σ v, X (φ.vertex v) => (⟨φ.vertex p.1, p.2⟩ : Σ w, X w) :=
    (Equiv.sigmaCongrLeft (β := X) φ.vertex).bijective
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun p : Σ v, X (φ.vertex v) => (⟨φ.vertex p.1, p.2⟩ : Σ w, X w)) :=
    mdifferentiable_of_comp_sigmaMk fun _ => mdifferentiable_sigmaMk (X := X) _
  obtain ⟨F, hF⟩ := exists_biholomorph_of_bijective hl
    (.of_continuous_injective_isOpenMap hl.continuous hb.1
      (isOpenMap_sigma.2 fun v => isOpenMap_sigmaMk)) hb
  let pt : (Σ w, Fin (Δ.valence w)) → Σ w, X w := fun p => ⟨p.1, (Cs p.1).mark p.2⟩
  have hpt : ∀ t, pt ⟨φ.vertex (Cut.slotPoint Γ t).1,
      φ.place _ (Cut.slotPoint Γ t).2⟩ = pt (Cut.slotPoint Δ (φ.slot t)) :=
    fun t => congrArg pt (φ.place_slotPoint t)
  have hmark : ∀ i : Fin n, pt ⟨φ.vertex (graphLeg Γ i).1, φ.place _ (graphLeg Γ i).2⟩ =
      pt (graphLeg Δ i) := fun i => by
    rw [Cut.graphLeg_eq, Cut.graphLeg_eq]
    exact hpt (.inl i)
  have hedge : ∀ k : Fin Γ.numEdges,
      s(pt (Cut.slotPoint Δ (φ.slot (.inr (k, false)))),
        pt (Cut.slotPoint Δ (φ.slot (.inr (k, true))))) =
      s(pt (Cut.slotPoint Δ (.inr (φ.edge k, false))),
        pt (Cut.slotPoint Δ (.inr (φ.edge k, true)))) := fun k => by
    have h : ∀ b, φ.slot (.inr (k, b)) = .inr (φ.edge k, xor (φ.isReversed k) b) := fun b => rfl
    rw [h, h]
    cases φ.isReversed k
    · rfl
    · exact Sym2.eq_swap
  simp only [pt] at hpt hmark hedge
  refine (hΔ.eq (hΓ.map F) ?_ fun j => ?_).symm
  · rw [image_union, image_iUnion]
    simp only [hF, Cut.graphJoins_eq_range, ← range_comp, ← image_comp, comp_def, Sym2.map_map,
      Sym2.map_mk]
    rw [← φ.vertex.surjective.iUnion_comp, ← φ.edge.surjective.range_comp]
    simp only [comp_def, hpt, hedge]
    rfl
  · simp [hF, hmark]

/-- The vertex map keeps the integrals. -/
theorem integral_pullback_vertexMap (hM : M.IsDeligneMumford) (v : Fin Γ.numVertices)
    (a : ComplexCohomology (M.space (Γ.genus v) (Γ.valence v))) :
    M.integral (Δ.genus (φ.vertex v)) (Δ.valence (φ.vertex v))
        (ComplexCohomology.pullback (φ.vertexMap M v) a) =
      M.integral (Γ.genus v) (Γ.valence v) a := by
  have hcast : ∀ {g' n' g'' n'' : ℕ} (hg : g' = g'') (hn : n' = n'')
      (a : ComplexCohomology (M.space g'' n'')),
      M.integral g' n' (ComplexCohomology.pullback (Cut.Part.castMap M hg hn) a) =
        M.integral g'' n'' a := by
    intro g' n' g'' n'' hg hn a
    subst hg hn
    exact congrArg _ (DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) a)
  rw [vertexMap, ← singularCohomologyRingMap_map, hcast]
  exact integral_pullback_relabel hM (Γ.two_lt_valence v) _ a

/-- **Integration over the vertices of isomorphic graphs.** -/
theorem productIntegral_pullback_spaceMap (hM : M.IsDeligneMumford)
    (u : ComplexCohomology (∀ v, M.space (Γ.genus v) (Γ.valence v))) :
    M.productIntegral Δ.genus Δ.valence (ComplexCohomology.pullback (φ.spaceMap M) u) =
      M.productIntegral Γ.genus Γ.valence u := by
  have H := integralFacts_of_isDeligneMumford hM
  induction mem_span_piClass (fun v => finiteDimensional_cohomology_space hM (Γ.two_lt_valence v)) u
    using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    have key := productIntegral_prod_projections H Δ.two_lt_valence φ.vertex
      (fun v => ComplexCohomology.pullback (φ.vertexMap M v) (a v))
      (fun v => (ha v).imp fun _ h => h.pullback _) (List.nodup_finRange _) List.mem_finRange
    rw [piClass, H.integrates, ← piClass, pullback_piClass, List.ofFn_eq_map]
    refine Eq.trans (congrArg _ (congrArg List.prod
      (List.map_congr_left fun v _ => (pullback_proj_pullback
        (X := fun w => M.space (Δ.genus w) (Δ.valence w)) (φ.vertex v)
        (φ.vertexMap M v) (a v)).symm)))
      (key.trans (Finset.prod_congr rfl fun v _ => ?_))
    exact φ.integral_pullback_vertexMap hM v _
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul t y _ hy => simp only [map_smul, hy]

variable {C : Type} {Φ : ∀ g m, (Fin m → C) → ComplexCohomology (M.space g m)}

/-- The class of a colouring of isomorphic graphs. -/
theorem pullback_colouredClass (hΦ : IsColouredFamily Φ) (f : Δ.Slot → C) :
    ComplexCohomology.pullback (φ.spaceMap M) (colouredClass Φ Γ (f ∘ φ.slot)) =
      colouredClass Φ Δ f := by
  have hv : ∀ v, ComplexCohomology.pullback (φ.vertexMap M v)
      (Φ (Γ.genus v) (Γ.valence v) ((f ∘ φ.slot) ∘ Γ.slot v)) =
        Φ (Δ.genus (φ.vertex v)) (Δ.valence (φ.vertex v)) (f ∘ Δ.slot (φ.vertex v)) := fun v => by
    rw [vertexMap, ← singularCohomologyRingMap_map, hΦ.relabel _ _ (Γ.two_lt_valence v),
      Cut.Part.pullback_castMap_family]
    refine congrArg _ (funext fun i => ?_)
    simp only [comp_apply, ← slot_place]
    exact congrArg f (congrArg _ (by simp))
  rw [colouredClass, map_list_prod, List.map_ofFn]
  refine Eq.trans (congrArg List.prod ?_) (prod_map_eq_prod_ofFn (commute_vertexClass hΦ f)
    (List.nodup_ofFn.2 φ.vertex.injective) fun w => List.mem_ofFn.2 (φ.vertex.surjective w))
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun v => ?_)
  rw [Function.comp_apply, Function.comp_apply, ← hv, ComplexCohomology.pullback,
    singularCohomologyRingMap_map, ComplexCohomology.pullback, singularCohomologyRingMap_map]
  rfl

/-- **The term of a coloured graph depends only on its isomorphism class.** -/
theorem pullback_colouredTerm (hΦ : IsColouredFamily Φ) {E : C → C → ℂ}
    (hE : ∀ x y, E x y = E y x) (S : Finset C) (p : Fin n → C) :
    ComplexCohomology.pullback (φ.spaceMap M) (colouredTerm Φ E Γ S p) =
      colouredTerm Φ E Δ S p := by
  rw [colouredTerm, map_sum, colouredTerm]
  refine Finset.sum_bij' (fun f _ => f ∘ φ.slot.symm) (fun f _ => f ∘ φ.slot) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_colourings] at hf ⊢
    exact ⟨fun l => hf.1 l, fun h => hf.2 _⟩
  · intro f hf
    rw [mem_colourings] at hf ⊢
    exact ⟨fun l => hf.1 l, fun h => hf.2 _⟩
  · intro f _
    funext s
    simp
  · intro f _
    funext s
    simp
  · intro f _
    rw [map_smul, ← φ.pullback_colouredClass hΦ (f ∘ φ.slot.symm)]
    refine congrArg₂ (· • ·) ?_
      (by rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id])
    rw [colouredWeight, colouredWeight, ← φ.edge.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h : ∀ b, (f ∘ φ.slot.symm) (.inr (φ.edge k, b)) =
        f (.inr (k, xor (φ.isReversed k) b)) := fun b => by simp [slot]
    rw [h, h]
    cases φ.isReversed k
    · rfl
    · exact hE _ _

end StableGraph.Iso

namespace ModuliIntersectionData.IsDeligneMumford

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V} {Θ Ω : M.ClassFamily V}

/-- **The push-forward of the class of a stable graph depends only on its isomorphism class.** -/
theorem isPushforward_graphTerm (hM : M.IsDeligneMumford) (hη : η.Nondegenerate) (hs : η.IsSymm)
    (R : RMatrix η) (hΘ : Θ ∈ M.naturalFamilies V)
    (heven : ∀ g n, 2 < 2 * g + n → ∀ x, IsEvenClass (Θ g n x)) {g n : ℕ} {Γ Δ : StableGraph g n}
    (φ : Γ.Iso Δ) {r : ℕ} (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V)
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
      (M.graphTerm hη R b Θ Γ v) β) :
    IsPushforward (M.glueGraph Δ) (M.productIntegral Δ.genus Δ.valence) (M.integral g n)
      (M.graphTerm hη R b Θ Δ v) β := by
  classical
  let W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
    fun g n => if h : 2 < 2 * g + n then (hΘ g n h).1.choose else 0
  have hW : ∀ g n, 2 < 2 * g + n → ∀ x, Θ g n x = W g n x := fun g n h x => by
    simpa only [W, dif_pos h] using (hΘ g n h).1.choose_spec x
  have hc := isColouredFamily_vertexCoeff W (gluingCalculus_of_isDeligneMumford hM).toPsiGluingFacts
    (fun g n h x => hW g n h x ▸ heven g n h x)
    (fun g n h σ x => by rw [← hW g n h, ← hW g n h, (hΘ g n h).2]) b
  have hterm : M.graphTerm hη R b Θ Δ v =
      ComplexCohomology.pullback (φ.spaceMap M) (M.graphTerm hη R b Θ Γ v) := by
    rw [graphTerm_eq W hW R b b, graphTerm_eq W hW R b b, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, φ.pullback_colouredTerm hc (edgeMatrix_symm hη R b hs)]
  have hglue : (M.glueGraph Γ).comp (φ.spaceMap M) = M.glueGraph Δ :=
    ContinuousMap.ext fun x => φ.glueGraph_spaceMap hM x
  rw [hterm, ← hglue]
  exact IsPushforward.comp_of_integral_eq (φ.productIntegral_pullback_spaceMap hM) hβ

open Classical in
/-- **The action of an `R`-matrix is the sum over isomorphism classes of stable graphs**, weighted
by `1 / |Aut Γ|`: the push-forwards `β [Γ] = ξ_{Γ*}(…)` depend only on the isomorphism class of `Γ`,
and `RΘ` is the sum of `β [Γ] / |Aut Γ|`.  The classes have even degree, as those of a semisimple
theory do: for odd ones the class of a graph depends on the order of its vertices. -/
theorem isRMatrixAction_iff_sum_classes (hM : M.IsDeligneMumford) (hη : η.Nondegenerate)
    (hs : η.IsSymm) (R : RMatrix η) (hΘ : Θ ∈ M.naturalFamilies V)
    (heven : ∀ g n, 2 < 2 * g + n → ∀ x, IsEvenClass (Θ g n x)) :
    M.IsRMatrixAction hη R Θ Ω ↔ ∀ g n, 2 < 2 * g + n → ∀ (v : Fin n → V) (r : ℕ)
      (b : Module.Basis (Fin r) ℂ V),
      ∃ β : Quotient (StableGraph.isoSetoid g n) → ComplexCohomology (M.space g n),
        (∀ Γ : StableGraph g n, IsPushforward (M.glueGraph Γ)
          (M.productIntegral Γ.genus Γ.valence) (M.integral g n) (M.graphTerm hη R b Θ Γ v)
          (β (Quotient.mk _ Γ))) ∧
        Ω g n v = ∑ c, (Nat.card (c.out.Iso c.out) : ℂ)⁻¹ • β c := by
  constructor
  · intro h g n hs' v r b
    obtain ⟨β, hβ, hΩ⟩ := h g n hs' v r b
    have hβ' : ∀ Γ, β (Quotient.mk (StableGraph.isoSetoid g n) Γ).out = β Γ := fun Γ => by
      obtain ⟨φ⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (StableGraph.isoSetoid g n) Γ))
      exact StableMappingClass.IsPushforward.unique
        ((intersectionFacts_of_isDeligneMumford hM).eq_zero_of_integral_mul g n hs')
        (isPushforward_graphTerm hM hη hs R hΘ heven φ b v (hβ _)) (hβ Γ)
    refine ⟨fun c => β c.out, fun Γ => (congrArg _ (hβ' Γ)).mpr (hβ Γ), ?_⟩
    rw [hΩ, ← StableGraph.sum_weight_smul_eq_sum_classes fun c => β c.out]
    simp only [hβ']
  · intro h g n hs' v r b
    obtain ⟨β, hβ, hΩ⟩ := h g n hs' v r b
    exact ⟨fun Γ => β (Quotient.mk _ Γ), hβ, hΩ.trans
      (StableGraph.sum_weight_smul_eq_sum_classes β).symm⟩

end ModuliIntersectionData.IsDeligneMumford

end
