import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Insert
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.StringNet.VertexErasureLift

/-!
# Drawn decompositions joined by moves

Decompositions with their orientations and first sides are joined when drawn erasures and their
inverses lead from one to the other. Then an operator of the cylinder into one gives one into the
other.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w v u s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- A drawn decomposition with an orientation of its edges and first sides of its faces. -/
structure Drawing (σ : SurfaceOrientation S) : Type (max s (t + 1)) where
  D : Type t
  V : Type t
  E : Type t
  F : Type t
  [finite : Finite D]
  map : CombinatorialMapB D V E F
  orientation : _root_.StringNet.Orientation map
  base : {b : F → D // ∀ f, map.face (b f) = f}
  decomposition : CellDecomposition σ map base

variable {σ : SurfaceOrientation S}

/-- A drawing has finitely many darts. -/
instance Drawing.instFiniteDarts (X : Drawing.{s, t} σ) : Finite X.D :=
  X.finite

/-- A decomposition with an orientation as a drawing. -/
abbrev Drawing.of {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) : Drawing.{s, t} σ :=
  ⟨D, V, E, F, M, o, base, Δ⟩

/-- The second drawing is the first with a vertex erased. -/
def ErasesVertex (X Y : Drawing.{s, t} σ) : Prop :=
  ∃ (ι : Y.D → X.D) (d : X.D), X.map.IsVertexErasure Y.map ι d ∧
    (∀ x, Y.orientation.1 x = X.orientation.1 (ι x)) ∧
    (∀ f, X.base.1 (X.map.face (ι (Y.base.1 f))) = ι (Y.base.1 f)) ∧
    Extends Y.decomposition X.decomposition ι

/-- The second drawing is the first with an edge erased. -/
def ErasesEdge (X Y : Drawing.{s, t} σ) : Prop :=
  ∃ (ι : Y.D → X.D) (d : X.D), X.map.IsEdgeErasure Y.map ι d ∧
    (∀ x, Y.orientation.1 x = X.orientation.1 (ι x)) ∧
    X.base.1 (X.map.face d) = d ∧
    X.base.1 (X.map.face (X.map.flip d)) = X.map.flip d ∧
    (∀ f, ι (Y.base.1 f) = (X.map.rot⁻¹ * X.map.flip) d ∨
      X.base.1 (X.map.face (ι (Y.base.1 f))) = ι (Y.base.1 f)) ∧
    Extends Y.decomposition X.decomposition ι

/-- Moves lead from one drawing to the other. -/
def IsJoined : Drawing.{s, t} σ → Drawing.{s, t} σ → Prop :=
  Relation.EqvGen fun X Y => ErasesVertex X Y ∨ ErasesEdge X Y

theorem IsJoined.refl (X : Drawing.{s, t} σ) : IsJoined X X :=
  Relation.EqvGen.refl X

theorem IsJoined.symm {X Y : Drawing.{s, t} σ} (h : IsJoined X Y) : IsJoined Y X :=
  Relation.EqvGen.symm _ _ h

theorem IsJoined.trans {X Y Z : Drawing.{s, t} σ} (h : IsJoined X Y) (h' : IsJoined Y Z) :
    IsJoined X Z :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Operators of the cylinder exist along moves. -/
theorem IsJoined.exists_isCylinderOperator_iff (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsAlgClosed k] [CharZero k]
    [IsSpherical C] [IsFusion k C]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) {X Y : Drawing.{s, t} σ} (h : IsJoined X Y) :
    (∃ f, IsCylinderOperator k r Dg Δ o X.decomposition X.orientation f) ↔
      ∃ f, IsCylinderOperator k r Dg Δ o Y.decomposition Y.orientation f := by
  induction h with
  | rel X Y h =>
    rcases h with ⟨ι, d, h, ho, hb, he⟩ | ⟨ι, d, h, ho, hd, hd', hb, he⟩
    · exact ⟨fun ⟨f, hf⟩ => ⟨_, .glue hf (.eraseVertex h ho hb he)⟩,
        fun ⟨f, hf⟩ => ⟨_, .glue hf (.addVertex h ho hb he)⟩⟩
    · exact ⟨fun ⟨f, hf⟩ => ⟨_, .glue hf (.eraseEdge h ho hd hd' hb he)⟩,
        fun ⟨f, hf⟩ => ⟨_, .glue hf (.addEdge h ho hd hd' hb he)⟩⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Equal paths extend each other. -/
theorem extends_of_arc_eq {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
    {Δ' : CellDecomposition σ M' base'} {ι : D → D'}
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Δ.arc x t = Δ'.arc (ι x) t) : Extends Δ Δ' ι :=
  fun x => ⟨id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _, h x⟩

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {q : ℕ}

/-- The decomposition of a layout with an orientation and first sides. -/
noncomputable def Layout.drawing (L : Layout σ M q) (o : _root_.StringNet.Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) : Drawing.{s, t} σ :=
  Drawing.of (L.exists_decomposition base).choose o

theorem Layout.drawing_arc (L : Layout σ M q) (o : _root_.StringNet.Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (L.drawing o base).decomposition.arc d t = L.path d t :=
  (L.exists_decomposition base).choose_spec d t ht

/-- The layout carries, with some choices, a drawing joined to `X`. -/
def Layout.IsJoinedTo (L : Layout σ M q) (X : Drawing.{s, t} σ) : Prop :=
  ∃ o base, IsJoined X (L.drawing o base)

/-- All choices on the layout are joined. -/
def Layout.IsFree (L : Layout σ M q) : Prop :=
  ∀ o base o' base', IsJoined (L.drawing o base) (L.drawing o' base')

section Moves

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {q' : ℕ}
  {ι : D' → D} {d : D} {L : Layout σ M q} {L' : Layout σ M' q'}

/-- An orientation extended over the new edge of an erasure, which leaves along `inr false`. -/
abbrev extendOrientation {D V E F V₂ E₂ F₂ : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂}
    (h : M₂.IsEdgeErasure M Sum.inl (Sum.inr false))
    (hflip : M₂.flip (Sum.inr false) = Sum.inr true) (o : _root_.StringNet.Orientation M) :
    _root_.StringNet.Orientation M₂ :=
  ⟨Sum.elim o.1 fun b => !b, by
    rintro (a | (_ | _))
    · rw [← h.flip_apply a]
      exact o.2 a
    · rw [hflip]; rfl
    · rw [← hflip, M₂.flip_flip, hflip]; rfl⟩

/-- An edge is erased, the first side of the new face just after it. -/
theorem isJoined_eraseEdge (h : M.IsEdgeErasure M' ι d) (o : _root_.StringNet.Orientation M)
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
    (hb : base'.1 (h.faceMap (M.face d)) = (_root_.StringNet.exists_next_eq h).choose)
    (hpath : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, L'.path x t = L.path (ι x) t) :
    IsJoined (L.drawing o ⟨_, _root_.StringNet.face_splitFirstSide h base'.2⟩)
      (L'.drawing (_root_.StringNet.restrictOrientation h o) base') := by
  have e : _root_.StringNet.mergedFirstSide h base'.1 = base'.1 := by
    funext f
    rw [_root_.StringNet.mergedFirstSide]
    split_ifs with hf
    · rw [hf, hb]
    · rfl
  refine Relation.EqvGen.rel _ _ (.inr ⟨ι, d, h, fun _ => rfl,
    _root_.StringNet.splitFirstSide_face h, _root_.StringNet.splitFirstSide_face_flip h,
    fun f => ?_, extends_of_arc_eq fun x t ht => ?_⟩)
  · have h1 := _root_.StringNet.mergedFirstSide_spec h base'.2 f
    rw [e] at h1
    exact h1
  · show (L'.drawing _ base').decomposition.arc x t = _
    rw [L'.drawing_arc _ base' x ht, L.drawing_arc o _ (ι x) ht]
    exact hpath x t ht

/-- A vertex is erased. -/
theorem isJoined_eraseVertex (h : M.IsVertexErasure M' ι d)
    (o' : _root_.StringNet.Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
    {Δ : CellDecomposition σ M' base'}
    (hpath : ∀ x, ∃ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Δ.arc x (c * t) = L.path (ι x) t) :
    IsJoined (L.drawing (_root_.StringNet.liftOrientation h o')
      ⟨_, _root_.StringNet.face_liftBase h base'.2⟩) (Drawing.of Δ o') := by
  refine Relation.EqvGen.rel _ _ (.inl ⟨ι, d, h, _root_.StringNet.liftOrientation_apply h o',
    _root_.StringNet.liftBase_face h base'.2, fun x => ?_⟩)
  obtain ⟨c, hc, hx⟩ := hpath x
  refine ⟨fun t => c * t, mul_zero c, fun a _ b _ hab => mul_lt_mul_of_pos_left hab hc.1,
    continuousOn_const.mul continuousOn_id, fun t ht => ⟨mul_nonneg hc.1.le ht.1, ?_⟩,
    fun t ht => ?_⟩
  · nlinarith [ht.1, ht.2, hc.1, hc.2]
  · show Δ.arc x (c * t) = _
    rw [L.drawing_arc _ _ (ι x) ht]
    exact hx t ht

end Moves

section Renaming

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}

/-- Decompositions with the same paths under other names are joined. -/
theorem Layout.isJoined_of_equiv [Nonempty D] (L : Layout σ M q) (e : D' ≃ D)
    (hrot : ∀ x, e (M'.rot x) = M.rot (e x)) (hflip : ∀ x, e (M'.flip x) = M.flip (e x))
    (o : _root_.StringNet.Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ (o' : _root_.StringNet.Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}),
      (∀ x, o'.1 x = o.1 (e x)) ∧
      ∀ Δ : CellDecomposition σ M' base', (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Δ.arc x t = L.path (e x) t) →
        IsJoined (L.drawing o base) (Drawing.of Δ o') := by
  classical
  let o' : _root_.StringNet.Orientation M' := ⟨fun x => o.1 (e x), fun x => by
    show o.1 (e (M'.flip x)) = _
    rw [hflip]; exact o.2 _⟩
  have hcyc : ∀ x y, M'.face x = M'.face y ↔ M.face (e x) = M.face (e y) := by
    intro x y
    have hconj : ∀ n : ℕ, ∀ x, e (((M'.rot⁻¹ * M'.flip) ^ n) x) =
        ((M.rot⁻¹ * M.flip) ^ n) (e x) := by
      intro n
      induction n with
      | zero => exact fun x => rfl
      | succ n ih =>
        intro x
        rw [pow_succ', pow_succ']
        simp only [Equiv.Perm.mul_apply]
        rw [← ih]
        have hr : ∀ z, e (M'.rot⁻¹ z) = M.rot⁻¹ (e z) := fun z => by
          rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← hrot]
          simp
        rw [hr, hflip]
    rw [M'.face_eq_iff, M.face_eq_iff]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact ⟨n, by rw [zpow_natCast, ← hconj]⟩
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [← hconj] at hn
      exact ⟨n, by rw [zpow_natCast, e.injective hn]⟩
  let base' : {b : F' → D' // ∀ f, M'.face (b f) = f} :=
    ⟨fun f => e.symm (base.1 (M.face (e (Function.surjInv M'.face_surjective f)))), fun f => by
      refine Eq.trans ?_ (Function.surjInv_eq M'.face_surjective f)
      rw [hcyc, Equiv.apply_symm_apply, base.2]⟩
  refine ⟨o', base', fun _ => rfl, fun Δ hΔ => ?_⟩
  -- both come from a vertex put in the middle of one edge
  obtain ⟨b⟩ := (inferInstance : Nonempty D)
  obtain ⟨V₂, E₂, F₂, M₂, h, L₂, -, -, hpath, -⟩ := L.exists_insertVertex b (u := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (Q := 2 * q) (Nat.mul_pos two_pos L.parts_pos) fit_half
  have h' : M₂.IsVertexErasure M' (fun x => Sum.inl (e x)) (Sum.inr false) :=
    { rot_rot := h.rot_rot
      rot_ne := h.rot_ne
      rot_ne_flip := h.rot_ne_flip
      injective := h.injective.comp e.injective
      range_eq := by
        rw [← h.range_eq]
        exact e.surjective.range_comp Sum.inl
      rot_apply := fun x => by rw [hrot, h.rot_apply]
      flip_apply := fun x h1 h2 => by rw [hflip, h.flip_apply _ h1 h2]
      flip_apply_flip := fun x h1 => by rw [hflip, h.flip_apply_flip _ h1] }
  have h1 := isJoined_eraseVertex (L := L₂) h o base (Δ := (L.exists_decomposition base).choose)
    fun x => by
      obtain ⟨c, hc, hx⟩ := hpath x
      refine ⟨c, hc, fun t ht => ?_⟩
      refine (L.drawing_arc o base x ?_).trans (hx t ht)
      exact ⟨mul_nonneg hc.1.le ht.1, by nlinarith [ht.1, ht.2, hc.1, hc.2]⟩
  have h2 := isJoined_eraseVertex (L := L₂) h' o' base' (Δ := Δ) fun x => by
    obtain ⟨c, hc, hx⟩ := hpath (e x)
    refine ⟨c, hc, fun t ht => ?_⟩
    rw [hΔ x _ ⟨mul_nonneg hc.1.le ht.1, by nlinarith [ht.1, ht.2, hc.1, hc.2]⟩]
    exact hx t ht
  have eo : _root_.StringNet.liftOrientation h' o' = _root_.StringNet.liftOrientation h o :=
    _root_.StringNet.liftOrientation_eq h' fun x =>
      _root_.StringNet.liftOrientation_apply h o (e x)
  have eb : (⟨_, _root_.StringNet.face_liftBase h' base'.2⟩ :
      {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f}) =
        ⟨_, _root_.StringNet.face_liftBase h base.2⟩ := by
    refine Subtype.ext (_root_.StringNet.liftBase_eq h' base'.2 fun f => ?_)
    show _root_.StringNet.liftBase h base.2 (M₂.face (Sum.inl (e (base'.1 f)))) =
      Sum.inl (e (base'.1 f))
    simp only [base', Equiv.apply_symm_apply]
    exact _root_.StringNet.liftBase_face h base.2 _
  rw [eo, eb] at h2
  exact h1.symm.trans h2

/-- Layouts with the same paths have joined drawings with the same choices. -/
theorem Layout.isJoined_of_paths [Nonempty D] (L : Layout σ M q)
    {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
    (hΔ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Δ.arc x t = L.path x t)
    (o : _root_.StringNet.Orientation M) : IsJoined (L.drawing o base) (Drawing.of Δ o) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty D)
  obtain ⟨V₂, E₂, F₂, M₂, h, L₂, -, -, hpath, -⟩ := L.exists_insertVertex b (u := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (Q := 2 * q) (Nat.mul_pos two_pos L.parts_pos) fit_half
  have key : ∀ Δ' : CellDecomposition σ M base,
      (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Δ'.arc x t = L.path x t) →
      IsJoined (L₂.drawing (_root_.StringNet.liftOrientation h o)
        ⟨_, _root_.StringNet.face_liftBase h base.2⟩) (Drawing.of Δ' o) := fun Δ' hΔ' =>
    isJoined_eraseVertex (L := L₂) h o base fun x => by
      obtain ⟨c, hc, hx⟩ := hpath x
      refine ⟨c, hc, fun t ht => (hΔ' x _ ?_).trans (hx t ht)⟩
      exact ⟨mul_nonneg hc.1.le ht.1, by nlinarith [ht.1, ht.2, hc.1, hc.2]⟩
  exact (key _ fun x t ht => L.drawing_arc o base x ht).symm.trans (key Δ hΔ)

end Renaming

end BordismPresentation.StringNets
