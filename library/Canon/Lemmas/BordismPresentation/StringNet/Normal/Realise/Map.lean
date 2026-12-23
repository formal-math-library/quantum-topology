import Canon.BordismPresentation.StringNet.Decomposition
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.DualEdge
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Slides
import Canon.Lemmas.StringNet.Space

/-!
# The realisation of normal forms by dual graphs

The class of the dual graph drawn at the centres respects the relations of the string-net space of
the dual graphs: it is linear in the colour of every vertex and a morphism may slide along every
edge.  So it is a linear map from the normal forms to the string nets.

## Main definitions and results

* `BordismPresentation.StringNets.realiseClass`: the class of the central dual graph.
* `BordismPresentation.StringNets.realise`: the linear map.
* `BordismPresentation.StringNets.exists_isDualGraph_realise`: its values are classes of dual
  graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

section Toolkit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A recolouring that changes the colour of one vertex only. -/
theorem recolourAll_eq_recolourGraph {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
    (G : ColouredGraph C σ U)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (G.colour a.1, a.2)))
    (v : Fin G.numVertices) (h : ∀ w, w ≠ v → c w = G.vertexColour w) :
    recolourAll G G.colour c = recolourGraph G v (c v) := by
  have : c = Function.update G.vertexColour v (c v) := funext fun w => by
    rcases eq_or_ne w v with rfl | hne
    · rw [Function.update_self]
    · rw [Function.update_of_ne hne, h w hne]
  exact colouredGraph_ext (congrArg (fun c => GraphData.mk G.numVertices G.numEdges G.vertex
    G.edge G.source G.target G.colour G.halfEdges c) this)

end Toolkit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)

variable (k) in
/-- The class of the dual graph drawn at the centres. -/
noncomputable def realiseClass (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) :
    NetSpace k C σ (range Δ.point)ᶜ :=
  netClass k σ (Finsupp.single ((centralPlaces M).dualGraph Δ o X ψ) 1)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [T2Space S] in
/-- The class is linear in the colour of each vertex. -/
theorem sum_smul_realiseClass (X : E → C) (f : F) {n : ℕ} (x : Fin n → k)
    (ψ₀ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)
    (ψ : Fin n → ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)
    (hoff : ∀ i f', f' ≠ f → ψ i f' = ψ₀ f') (h0 : ∑ i, x i • ψ i f = 0) :
    ∑ i, x i • realiseClass k Δ o X (ψ i) = 0 := by
  obtain ⟨v, rfl⟩ := (faceNumber M).symm.surjective f
  set G := (centralPlaces M).dualGraph Δ o X ψ₀
  have key : ∀ i, (centralPlaces M).dualGraph Δ o X (ψ i) = recolourGraph G v
      (ψ i ((faceNumber M).symm v) ≫ eqToHom (dualWord_eq o X _).symm) := fun i =>
    recolourAll_eq_recolourGraph G ((centralPlaces M).dualData Δ o X (ψ i)).vertexColour v
      fun w hw => congrArg (· ≫ eqToHom (dualWord_eq o X _).symm)
        (hoff i _ fun e => hw ((faceNumber M).symm.injective e))
  simp only [realiseClass, key]
  refine sum_smul_netClass_recolour G v x _ ?_
  simp only [← Linear.smul_comp, ← Preadditive.sum_comp, h0, Limits.zero_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A morphism slides along every edge.** -/
theorem realiseClass_slide (X Y : E → C) (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶ listObj (fun d => _root_.StringNet.mixed (o.1 d) (X (M.edge d))
      (Y (M.edge d))) (_root_.StringNet.walk M (base.1 f))) :
    realiseClass k Δ o X
        (fun f => ψ f ≫ listMap (fun d => _root_.StringNet.toSource (o.1 d) (g (M.edge d))) _) =
      realiseClass k Δ o Y
        (fun f => ψ f ≫ listMap (fun d => _root_.StringNet.toTarget (o.1 d) (g (M.edge d))) _) := by
  set G := (centralPlaces M).dualGraph Δ o X
    fun f => ψ f ≫ listMap (fun d => _root_.StringNet.toSource (o.1 d) (g (M.edge d))) _
  let F : ColouredGraph C σ (range Δ.point)ᶜ → _ := fun G => netClass k σ (Finsupp.single G 1)
  have hs : Slides F G fun j => g ((edgeNumber M).symm j) :=
    isLocalIn_netClass.slides subset_rfl Finset.univ
      (fun i _ => ⟨self_mem_nhdsWithin, self_mem_nhdsWithin,
        fun τ hτ => (centralPlaces M).exists_stretch Δ G (fun _ => rfl) hτ⟩)
      _ fun i hi => absurd (Finset.mem_univ i) hi
  have he : ∀ d, M.edge d = (edgeNumber M).symm (dualHalfEdge o d).1 := fun d =>
    ((edgeNumber M).symm_apply_apply _).symm
  have hmix : ∀ l : List D, listObj (fun d => _root_.StringNet.mixed (o.1 d) (X (M.edge d))
      (Y (M.edge d))) l = listObj (fun a => _root_.StringNet.mixed a.2
        (X ((edgeNumber M).symm a.1)) (Y ((edgeNumber M).symm a.1))) (l.map (dualHalfEdge o)) :=
    fun l => listObj_map_eq fun d _ => by rw [← he]
  refine (congrArg (fun c => F (recolourAll G _ c)) (funext fun v => ?_)).symm.trans
    ((hs fun v => ψ ((faceNumber M).symm v) ≫ eqToHom (hmix _)).trans
      (congrArg (fun c => F (recolourAll G _ c)) (funext fun v => ?_)))
  · exact comp_listMap_map (fun d _ => ⟨by rw [← he], by rw [← he],
      congr_arg_heq (fun e => _root_.StringNet.toSource (o.1 d) (g e)) (he d)⟩) _ _ _ _
  · exact comp_listMap_map (fun d _ => ⟨by rw [← he], by rw [← he],
      congr_arg_heq (fun e => _root_.StringNet.toTarget (o.1 d) (g e)) (he d)⟩) _ _ _ _

variable (k) in
/-- **The realisation of normal forms by dual graphs.** -/
noncomputable def realise :
    _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ :=
  _root_.StringNet.lift (fun X ψ => realiseClass k Δ o X ψ)
    (fun X ψ ψ₁ ψ₂ f hoff hf => by
      have := sum_smul_realiseClass (k := k) Δ o X f ![1, -1, -1] ψ ![ψ, ψ₁, ψ₂]
        (fun i f' h => match i with
          | 0 => rfl
          | 1 => (hoff f' h).1
          | 2 => (hoff f' h).2)
        (by
          rw [Fin.sum_univ_three]
          show (1 : k) • ψ f + (-1 : k) • ψ₁ f + (-1 : k) • ψ₂ f = 0
          rw [hf]
          module)
      rw [Fin.sum_univ_three] at this
      change (1 : k) • realiseClass k Δ o X ψ + (-1 : k) • realiseClass k Δ o X ψ₁ +
        (-1 : k) • realiseClass k Δ o X ψ₂ = 0 at this
      rwa [one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_sub,
        sub_eq_zero] at this)
    (fun X ψ ψ₁ f c hoff hf => by
      have := sum_smul_realiseClass (k := k) Δ o X f ![1, -c] ψ ![ψ, ψ₁]
        (fun i f' h => match i with
          | 0 => rfl
          | 1 => hoff f' h)
        (by
          rw [Fin.sum_univ_two]
          show (1 : k) • ψ f + -c • ψ₁ f = 0
          rw [hf]
          module)
      rw [Fin.sum_univ_two] at this
      change (1 : k) • realiseClass k Δ o X ψ + -c • realiseClass k Δ o X ψ₁ = 0 at this
      rwa [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this)
    fun X Y g ψ => realiseClass_slide Δ o X Y g ψ

/-- The realisation of the normal form of a colouring is the class of its dual graph. -/
theorem realise_mk (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) :
    realise k Δ o (_root_.StringNet.mk k M o base.1 X ψ) =
      netClass k σ (Finsupp.single ((centralPlaces M).dualGraph Δ o X ψ) 1) :=
  _root_.StringNet.lift_mk _ _ _ _ X ψ

/-- **Its values are classes of dual graphs.** -/
theorem exists_isDualGraph_realise (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f) :
    ∃ G, IsDualGraph Δ o X ψ G ∧
      netClass k σ (Finsupp.single G 1) = realise k Δ o (_root_.StringNet.mk k M o base.1 X ψ) :=
  ⟨_, (centralPlaces M).isDualGraph_dualGraph Δ o X ψ, (realise_mk Δ o X ψ).symm⟩

end BordismPresentation.StringNets
