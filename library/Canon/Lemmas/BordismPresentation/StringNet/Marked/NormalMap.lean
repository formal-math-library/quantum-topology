import Canon.Lemmas.BordismPresentation.StringNet.Marked.DiscVertex
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Onto
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.DualEdge
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Map
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Slides
import Canon.Lemmas.StringNet.ExtendedSpace

/-!
# Normal forms on a surface with marked points as drawn string nets

A string net in normal form on a surface with marked points colours the dual graph with marked
points.  The class of this graph is linear in the vertex of every face, and morphisms slide along
its edges.  So the classes are a linear map from the normal forms to the drawn string nets.

## Main definitions

* `BordismPresentation.StringNets.markedRealise`: the linear map.

## Main results

* `BordismPresentation.StringNets.markedRealise_surjective`: it is onto.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open _root_.StringNet (discSource mixed signed toSource toTarget walk boundaryWord)
open scoped Manifold

universe w s v u t

/-- A transport after a morphism or before another form of it. -/
theorem comp_transport_of_heq {C : Type u} [Category.{v} C] {W A A' B B' L : C} (x : W ⟶ A)
    {m : A ⟶ B} {m' : A' ⟶ B'} (hm : HEq m m') (p : A = A') (hB : B = B') (q : B' = L)
    (r : B = L) : (x ≫ eqToHom p) ≫ m' ≫ eqToHom q = (x ≫ m) ≫ eqToHom r := by
  subst p hB q
  cases eq_of_heq hm
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {o : _root_.StringNet.Orientation M}
  {Y : F → Option (Center C)} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  (Δ : CellDecomposition σ M base)

variable (k Y) in
/-- The class of string nets with marked points of the graphs in the part of dual graphs. -/
noncomputable def partClass (G : ColouredGraph C σ (markedPart Δ {f | (Y f).isSome})) :
    MarkedSpace k σ (range Δ.point) (markedArc Δ) (discColour Y) :=
  markedClass k (range Δ.point) (markedArc Δ) (discColour Y) (G.ofSubset (subset_univ _))

/-- It is local off the vertices of the decomposition. -/
theorem isLocalIn_partClass : IsLocalIn k (range Δ.point)ᶜ (partClass k Y Δ) :=
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  (isLocalIn_markedClass (finite_range _) fun f => ⟨_, (markedArc_zero Δ f).symm⟩).comp_ofSubset _

omit [PivotalCategoryB C] in
/-- The part of the dual graph consists of the points off the vertices of the decomposition and of
the vertices of the graph. -/
theorem markedPart_subset {Φ : Set F} (A : E → C) (B : Φ → C)
    (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o B A f)) :
    markedPart Δ Φ ⊆ (range Δ.point)ᶜ ∪ range (markedDualData Δ o A B ψ).vertex :=
  union_subset_union_right _ (range_subset_iff.2 fun f =>
    ⟨markedVertexNumber M Φ (.inr f), markedDualData_vertex Δ o A B ψ (.inr f)⟩)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Vertices that add up to zero give colours that do. -/
theorem sum_smul_markedVertexColour {X : E → C} {f : F} {n : ℕ} {x : Fin n → k}
    {ψ : Fin n → ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f} (h0 : ∑ i, x i • ψ i f = 0) :
    ∀ z : F ⊕ {f | (Y f).isSome}, z = .inl f →
      ∑ i, x i • markedVertexColour (centreColour (ψ i)) z = 0 := by
  rintro _ rfl
  have h1 : ∑ i, x i • bendDisc (Y f) (ψ i f) = 0 := by
    have := congrArg (bendDiscEquiv k (Y f) _) h0
    simp only [map_sum, map_smul, map_zero] at this
    exact this
  simp only [markedVertexColour, centreColour, ← Linear.smul_comp, ← Preadditive.sum_comp, h1,
    Limits.zero_comp]

variable [T2Space S] (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))

variable (k) in
/-- The class of the dual graph with marked points coloured by a normal form. -/
noncomputable def markedRealiseClass (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) :
    MarkedSpace k σ (range Δ.point) (markedArc Δ) (discColour Y) :=
  partClass k Y Δ (markedDualGraph Δ o X (discColour Y) (centreColour ψ) hΦ)

/-- **The class is linear** in the vertex of each face. -/
theorem sum_smul_markedRealiseClass (X : E → C) (f : F) {n : ℕ} (x : Fin n → k)
    (ψ₀ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
    (ψ : Fin n → ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
    (hoff : ∀ i f', f' ≠ f → ψ i f' = ψ₀ f') (h0 : ∑ i, x i • ψ i f = 0) :
    ∑ i, x i • markedRealiseClass k Δ hΦ X (ψ i) = 0 := by
  set G := markedDualGraph Δ o X (discColour Y) (centreColour ψ₀) hΦ
  set v := markedVertexNumber M {f | (Y f).isSome} (.inl f)
  have hcol : ∀ i, ∀ z ≠ Sum.inl f, markedVertexColour (centreColour (ψ i)) z =
      markedVertexColour (centreColour ψ₀) z := by
    rintro i (f' | g) hz
    · simp only [markedVertexColour, centreColour, hoff i f' fun h => hz (congrArg _ h)]
    · rfl
  have key : ∀ i, markedDualGraph Δ o X (discColour Y) (centreColour (ψ i)) hΦ = recolourGraph G v
      ((markedDualData Δ o X (discColour Y) (centreColour (ψ i))).vertexColour v) := fun i =>
    recolourAll_eq_recolourGraph G _ v fun w hw => congrArg (CategoryStruct.comp · (castLine _))
      (hcol i _ fun h => hw ((Equiv.symm_apply_eq _).1 h))
  simp only [markedRealiseClass, key]
  refine (isLocalIn_partClass Δ).sum_smul_recolour G (markedPart_subset Δ X _ _) ?_ x _ ?_
  · change (markedDualData Δ o X (discColour Y) (centreColour ψ₀)).vertex v ∉ _
    rw [markedDualData_vertex]
    exact fun h => Δ.cell_notMem f _ (interior_unitSquare ▸ squareCentre_mem_interior) (.inl h)
  · have := sum_smul_markedVertexColour h0 _ ((markedVertexNumber M _).symm_apply_apply (.inl f))
    change ∑ i, x i • (markedVertexColour (centreColour (ψ i)) _ ≫ castLine _) = 0
    simp only [← Linear.smul_comp, ← Preadditive.sum_comp]
    exact (congrArg (CategoryStruct.comp · (castLine _)) this).trans Limits.zero_comp

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Morphisms slide** along the edges across the edges of the decomposition. -/
theorem markedRealiseClass_slide (X X' : E → C) (g : ∀ e, X e ⟶ X' e)
    (ψ : ∀ f, discSource (Y f) ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d)))
      (walk M (base.1 f))) :
    markedRealiseClass k Δ hΦ X
        (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
      markedRealiseClass k Δ hΦ X'
        (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) := by
  set B := discColour Y
  set n := markedEdgeNumber M {f | (Y f).isSome}
  let gS : ∀ x, Sum.elim X B x ⟶ Sum.elim X' B x
    | .inl e => g e
    | .inr f => 𝟙 (B f)
  set G := markedDualGraph Δ o X B (centreColour fun f =>
    ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) hΦ
  have hs : Slides (partClass k Y Δ) G fun i => gS (n.symm i) := by
    have : Finite V := Finite.of_surjective _ M.vert_surjective
    have hopen : IsOpen (range Δ.point)ᶜ := (finite_range _).isClosed.isOpen_compl
    refine (isLocalIn_partClass Δ).slides subset_union_left
      (Finset.univ.filter fun i => (n.symm i).isLeft) (fun i hi => ?_) _ fun i hi => ?_
    · obtain ⟨e, he⟩ := Sum.isLeft_iff.1 (Finset.mem_filter.1 hi).2
      have hedge : G.edge i = (centralPlaces M).crossPath Δ (positiveDart o e) :=
        (congrArg G.edge ((Equiv.symm_apply_eq n).1 he)).trans
          (markedDualData_edge Δ o X B _ (.inl e))
      refine ⟨mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ?_),
        mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ?_),
        fun τ hτ => (centralPlaces M).exists_stretch Δ G (congrFun hedge) hτ⟩
      · rw [← G.edge_zero, hedge]
        exact (centralPlaces M).crossPath_notMem_point Δ _ ⟨le_rfl, zero_le_one⟩
      · rw [← G.edge_one, hedge]
        exact (centralPlaces M).crossPath_notMem_point Δ _ ⟨zero_le_one, le_rfl⟩
    · have : ∀ x, ¬ x.isLeft → ∃ h : Sum.elim X B x = Sum.elim X' B x, gS x = eqToHom h
        | .inl e, h => absurd rfl h
        | .inr f, _ => ⟨rfl, rfl⟩
      exact this _ fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  -- the vertices of the graph with the morphisms left out
  let wS : ∀ x, 𝟙_ C ⟶ listObj (fun a => mixed a.2 (Sum.elim X B a.1) (Sum.elim X' B a.1))
      (markedHalfEdges base o {f | (Y f).isSome} x)
    | .inl f => bendDisc (Y f) (ψ f) ≫ eqToHom (discTarget_listObj
        (fun a => mixed a.2 (Sum.elim X B a.1) (Sum.elim X' B a.1)) (fun _ => rfl) (fun _ => rfl) f)
    | .inr f => 0
  have hnum : ∀ x, listObj (fun a => mixed a.2 (Sum.elim X B a.1) (Sum.elim X' B a.1))
      (markedHalfEdges base o {f | (Y f).isSome} x) = listObj (fun a => mixed a.2
        (Sum.elim X B (n.symm a.1)) (Sum.elim X' B (n.symm a.1)))
          ((markedHalfEdges base o {f | (Y f).isSome} x).map fun a => (n a.1, a.2)) :=
    fun x => listObj_map_eq fun a _ => by simp
  have key : ∀ {Z : E → C} {μ : ∀ d, mixed (o.1 d) (X (M.edge d)) (X' (M.edge d)) ⟶
        _root_.StringNet.leg M o Z d} {μ' : ∀ a : (E ⊕ {f | (Y f).isSome}) × Bool,
          mixed a.2 (Sum.elim X B a.1) (Sum.elim X' B a.1) ⟶ signed a.2 (Sum.elim Z B a.1)},
      (∀ d, HEq (μ d) (μ' (.inl (M.edge d), o.1 d))) →
      (∀ g, HEq (μ' (.inr g, false)) (𝟙 ((B g)ᘁ : C))) → ∀ x (L : List (C × Bool)) q (r : _ = L),
      (wS x ≫ eqToHom (hnum x)) ≫
          listMap (fun a : Fin (Nat.card _) × Bool => μ' (n.symm a.1, a.2)) _ ≫ eqToHom q =
        markedVertexColour (centreColour fun f => ψ f ≫ listMap μ _) x ≫ castLine r := by
    rintro Z μ μ' h h' x L q rfl
    rw [castLine, eqToHom_refl, Category.comp_id]
    refine (comp_listMap_map (μ := μ')
      (μ' := fun a : Fin (Nat.card _) × Bool => μ' (n.symm a.1, a.2))
      (s := fun a => (n a.1, a.2)) (fun a _ => ⟨by simp, by simp,
      congr_arg_heq (fun x => μ' (x, a.2)) (n.symm_apply_apply a.1).symm⟩) _ _ _
        (listObj_map_eq (o := lineLetter) (s := fun a => (Sum.elim Z B a.1, a.2))
          fun _ _ => rfl)).trans ?_
    rcases x with f | f
    · have hd := discTargetMap_heq (μ := μ) (base := base) (o := o) (fun d => ⟨rfl, rfl, h d⟩)
        (fun g => ⟨rfl, rfl, h' g⟩) f
      rw [Category.assoc]
      refine (comp_transport_of_heq (bendDisc (Y f) (ψ f)) hd _ (discTarget_listObj
        (fun a => signed a.2 (Sum.elim Z B a.1)) (fun _ => rfl) (fun _ => rfl) f) _
          ((discTarget_boundaryWord o Y Z f).trans
            (congrArg lineObj (map_markedHalfEdges o Z B f)).symm)).trans ?_
      rw [← bendDisc_comp]
      simp only [markedVertexColour, centreColour, castLine, Category.assoc, eqToHom_trans]
    · exact (congrArg (CategoryStruct.comp · (eqToHom _)) Limits.zero_comp).trans Limits.zero_comp
  refine (congrArg (fun c => partClass k Y Δ (recolourAll G _ c)) (funext fun v => ?_)).symm.trans
    ((hs fun v => wS ((markedVertexNumber M _).symm v) ≫ eqToHom (hnum _)).trans
      (congrArg (fun c => partClass k Y Δ (recolourAll G _ c)) (funext fun v => ?_)))
  · exact key (μ' := fun a => toSource a.2 (gS a.1)) (fun d => HEq.rfl)
      (fun g => heq_of_eq rightAdjointMate_id) _ _ _ _
  · exact key (μ' := fun a => toTarget a.2 (gS a.1)) (fun d => HEq.rfl) (fun g => HEq.rfl) _ _ _ _

variable (k) in
/-- **The string nets in normal form on a surface with marked points as drawn string nets.** -/
noncomputable def markedRealise : _root_.StringNet.extendedSpace k C M o base.1 Y →ₗ[k]
    MarkedSpace k σ (range Δ.point) (markedArc Δ) (discColour Y) :=
  _root_.StringNet.extendedLift (fun X ψ => markedRealiseClass k Δ hΦ X ψ)
    (fun X ψ ψ₁ ψ₂ f hoff hf => by
      have := sum_smul_markedRealiseClass (k := k) Δ hΦ X f ![1, -1, -1] ψ ![ψ, ψ₁, ψ₂]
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
      change (1 : k) • markedRealiseClass k Δ hΦ X ψ + (-1 : k) • markedRealiseClass k Δ hΦ X ψ₁ +
        (-1 : k) • markedRealiseClass k Δ hΦ X ψ₂ = 0 at this
      rwa [one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_sub,
        sub_eq_zero] at this)
    (fun X ψ ψ₁ f c hoff hf => by
      have := sum_smul_markedRealiseClass (k := k) Δ hΦ X f ![1, -c] ψ ![ψ, ψ₁]
        (fun i f' h => match i with
          | 0 => rfl
          | 1 => hoff f' h)
        (by
          rw [Fin.sum_univ_two]
          show (1 : k) • ψ f + -c • ψ₁ f = 0
          rw [hf]
          module)
      rw [Fin.sum_univ_two] at this
      change (1 : k) • markedRealiseClass k Δ hΦ X ψ + -c • markedRealiseClass k Δ hΦ X ψ₁ = 0
        at this
      rwa [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this)
    fun X X' g ψ => markedRealiseClass_slide Δ hΦ X X' g ψ

/-- Its value at a coloured graph in normal form is the class of the dual graph. -/
theorem markedRealise_mk (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) :
    markedRealise k Δ hΦ (_root_.StringNet.extendedMk k M o base.1 Y X ψ) =
      markedDualMk k Δ o hΦ X (centreColour ψ) :=
  (_root_.StringNet.extendedLift_mk _ _ _ _ X ψ).trans
    (markedClass_of_isMarkedGraph ⟨_, isMarkedGraph_markedDualData Δ o X _ _⟩)

/-- **Every string net with marked points has a normal form.** -/
theorem markedRealise_surjective : Function.Surjective (markedRealise (o := o) k Δ hΦ) := by
  intro x
  obtain ⟨y, rfl⟩ := (markedNull k σ (range Δ.point) (markedArc Δ) (discColour Y)).mkQ_surjective x
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨⟨a', ha⟩, b', hb⟩ := ha, hb
    exact ⟨a' + b', by rw [map_add, ha, hb, map_add]⟩
  | single G c =>
    obtain ⟨X, ψ, h⟩ := exists_markedMk_eq (k := k) Δ o hΦ G
    obtain ⟨ψ, rfl⟩ := centreColour_surjective X ψ
    refine ⟨c • _root_.StringNet.extendedMk k M o base.1 Y X ψ, ?_⟩
    rw [map_smul, markedRealise_mk, ← h, markedMk, ← map_smul, Finsupp.smul_single', mul_one]

end BordismPresentation.StringNets
