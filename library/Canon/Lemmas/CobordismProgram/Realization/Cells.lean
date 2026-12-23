import Canon.Lemmas.CobordismProgram.Realization.ChainWeights
import Canon.Lemmas.SSet.RealizationComponents
import Mathlib.Topology.Separation.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Topology.Maps.Basic

/-!
# The cells of a realization

Every point of a realization lies in the interior of exactly one non-degenerate simplex. So a
monomorphism realizes to a closed embedding, points are closed, and a compact set meets only
finitely many cells.

## Main definitions

* `CobordismProgram.Realization.cell`: the cell of a point.

## Main results

* `CobordismProgram.Realization.isClosedEmbedding_toTop_map`: monomorphisms give closed embeddings.
* `CobordismProgram.Realization.finite_cells_of_isCompact`: compact sets meet finitely many cells.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Set Limits

namespace CobordismProgram.Realization

variable {X Y : SSet.{u}}

/-- A pair of a non-degenerate simplex and a point with positive coordinates. -/
structure Point (X : SSet.{u}) where
  /-- The dimension. -/
  dim : ℕ
  /-- The non-degenerate simplex. -/
  simplex : X.nonDegenerate dim
  /-- The point of the topological simplex. -/
  weight : _root_.stdSimplex ℝ (Fin (dim + 1))
  /-- It is an interior point. -/
  pos : ∀ i, 0 < weight i

/-- The point `z` of the simplex `x` lies at `P`: on a face with positive coordinates, the face
being a degeneracy of the simplex of `P`. -/
def IsNormalForm {n : SimplexCategory} (x : X.obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) (P : Point X) : Prop :=
  ∃ (k : ℕ) (m : ⦋k⦌ ⟶ n) (_ : Mono m) (w : _root_.stdSimplex ℝ (Fin (k + 1)))
    (e : ⦋k⦌ ⟶ ⦋P.dim⦌) (_ : Epi e), (∀ i, 0 < w i) ∧ _root_.stdSimplex.map m w = z ∧
      X.map m.op x = X.map e.op P.simplex.1 ∧ _root_.stdSimplex.map e w = P.weight

/-- The image of positive weights under a surjection is positive. -/
theorem pos_map {a b : SimplexCategory} (e : a ⟶ b) [Epi e]
    {w : _root_.stdSimplex ℝ (Fin (a.len + 1))} (hw : ∀ i, 0 < w i) (j : Fin (b.len + 1)) :
    0 < _root_.stdSimplex.map e w j := by
  obtain ⟨i, rfl⟩ := SimplexCategory.epi_iff_surjective.1 ‹Epi e› j
  exact (hw i).trans_le (le_map_apply _ w i)

/-- The face that carries a point with positive weights is unique. -/
theorem face_unique {n : SimplexCategory} {k k' : ℕ} (m : ⦋k⦌ ⟶ n) [Mono m] (m' : ⦋k'⦌ ⟶ n)
    [Mono m'] (w : _root_.stdSimplex ℝ (Fin (k + 1))) (w' : _root_.stdSimplex ℝ (Fin (k' + 1)))
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (h : _root_.stdSimplex.map m w = _root_.stdSimplex.map m' w') :
    ∃ _ : k = k', (HEq m m') ∧ (HEq w w') := by
  have hi : Function.Injective m := SimplexCategory.mono_iff_injective.1 ‹_›
  have hi' : Function.Injective m' := SimplexCategory.mono_iff_injective.1 ‹_›
  have key : ∀ {k : ℕ} (m : ⦋k⦌ ⟶ n) (w : _root_.stdSimplex ℝ (Fin (k + 1))),
      Function.Injective m → (∀ i, 0 < w i) →
      range m = {j | 0 < _root_.stdSimplex.map m w j} := by
    intro k m w hi hw
    refine Subset.antisymm ?_ fun j hj => ?_
    · rintro _ ⟨i, rfl⟩
      exact (hw i).trans_le (le_map_apply _ w i)
    · by_contra hj'
      exact (ne_of_gt (show 0 < _root_.stdSimplex.map m w j from hj))
        (map_apply_eq_zero _ _ fun i e => absurd ⟨i, e⟩ hj')
  have hr : range m = range m' := by rw [key m w hi hw, key m' w' hi' hw', h]
  have hk : k = k' := by
    have e := congrArg Nat.card (congrArg (fun s : Set (Fin (n.len + 1)) => (s : Type)) hr)
    rw [Nat.card_range_of_injective hi, Nat.card_range_of_injective hi'] at e
    simpa using e
  subst hk
  have hm : m = m' := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    ((m.toOrderHom.monotone.strictMono_of_injective hi).range_inj
      (m'.toOrderHom.monotone.strictMono_of_injective hi') |>.1 hr))
  subst hm
  exact ⟨rfl, HEq.rfl, heq_of_eq (map_injective hi h)⟩

/-- A map of simplices is a surjection followed by an injection. -/
theorem exists_epi_mono {k : ℕ} {n : SimplexCategory} (φ : ⦋k⦌ ⟶ n) :
    ∃ (c : ℕ) (j : ⦋k⦌ ⟶ ⦋c⦌) (i : ⦋c⦌ ⟶ n), Epi j ∧ Mono i ∧ j ≫ i = φ :=
  ⟨_, factorThruImage φ, Limits.image.ι φ, inferInstanceAs (Epi (factorThruImage φ)),
    inferInstanceAs (Mono (Limits.image.ι φ)), Limits.image.fac φ⟩

/-- Weights are pushed forward along a composite in two steps. -/
theorem map_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (w : _root_.stdSimplex ℝ (Fin (a.len + 1))) :
    _root_.stdSimplex.map g (_root_.stdSimplex.map f w) = _root_.stdSimplex.map (f ≫ g) w := by
  have e : ((f ≫ g : a ⟶ c) : Fin (a.len + 1) → Fin (c.len + 1)) = g ∘ f := rfl
  rw [e, _root_.stdSimplex.map_comp_apply]

/-- A normal form exists. -/
theorem exists_isNormalForm {n : SimplexCategory} (x : X.obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) : ∃ P, IsNormalForm x z P := by
  obtain ⟨r, β, w, hw, hz⟩ := exists_positive_face z
  obtain ⟨c, j, m, hj, hm, hfac⟩ := exists_epi_mono (SimplexCategory.Hom.mk β : ⦋r⦌ ⟶ n)
  obtain ⟨d, e, he, y, hy⟩ := X.exists_nonDegenerate (X.map m.op x)
  refine ⟨⟨d, y, _root_.stdSimplex.map e (_root_.stdSimplex.map j w), pos_map e (pos_map j hw)⟩,
    c, m, hm, _, e, he, pos_map j hw, ?_, hy, rfl⟩
  let φ : ⦋r⦌ ⟶ n := SimplexCategory.Hom.mk β
  have e' : (φ : Fin (r + 1) → Fin (n.len + 1)) = ⇑β := rfl
  rw [map_comp, hfac]
  exact (congrArg (fun g => _root_.stdSimplex.map g w) e').trans hz

/-- The normal form is unique. -/
theorem IsNormalForm.unique {n : SimplexCategory} {x : X.obj (op n)}
    {z : _root_.stdSimplex ℝ (Fin (n.len + 1))} {P Q : Point X} (hP : IsNormalForm x z P)
    (hQ : IsNormalForm x z Q) : P = Q := by
  obtain ⟨k, m, hm, w, e, he, hw, hz, hy, hv⟩ := hP
  obtain ⟨k', m', hm', w', e', he', hw', hz', hy', hv'⟩ := hQ
  obtain ⟨hk, h₁, h₂⟩ := face_unique m m' w w' hw hw' (hz.trans hz'.symm)
  subst hk
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain ⟨d, y, v, hpos⟩ := P
  obtain ⟨d', y', v', hpos'⟩ := Q
  dsimp only at *
  obtain rfl := X.unique_nonDegenerate_dim _ e y rfl e' y' (hy.symm.trans hy')
  obtain rfl := X.unique_nonDegenerate_simplex _ e y rfl e' y' (hy.symm.trans hy')
  obtain rfl := X.unique_nonDegenerate_map _ e y rfl e' y (hy.symm.trans hy')
  obtain rfl := hv.symm.trans hv'
  rfl

/-- The normal form is natural in the simplex. -/
theorem IsNormalForm.map {n n' : SimplexCategory} (f : n' ⟶ n) {x : X.obj (op n)}
    {z : _root_.stdSimplex ℝ (Fin (n'.len + 1))} {P : Point X}
    (h : IsNormalForm (X.map f.op x) z P) : IsNormalForm x (_root_.stdSimplex.map f z) P := by
  obtain ⟨k, m, hm, w, e, he, hw, rfl, hy, hv⟩ := h
  obtain ⟨c, j, i, hj, hi, hfac'⟩ := exists_epi_mono (m ≫ f)
  obtain ⟨d, g, hg, y, hy'⟩ := X.exists_nonDegenerate (X.map i.op x)
  have : Epi (j ≫ g) := epi_comp _ _
  have hfac : X.map (j ≫ g).op y.1 = X.map e.op P.simplex.1 := by
    rw [← hy, op_comp, X.map_comp, ConcreteCategory.comp_apply]
    refine (congrArg (X.map j.op) hy'.symm).trans ?_
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← ConcreteCategory.comp_apply, ← X.map_comp,
      ← op_comp, ← op_comp, hfac']
  obtain ⟨d', y', v, hpos⟩ := P
  dsimp only at *
  obtain rfl := X.unique_nonDegenerate_dim _ (j ≫ g) y rfl e y' hfac
  obtain rfl := X.unique_nonDegenerate_simplex _ (j ≫ g) y rfl e y' hfac
  obtain rfl := X.unique_nonDegenerate_map _ (j ≫ g) y rfl e y hfac
  refine ⟨_, i, hi, _root_.stdSimplex.map j w, g, hg,
    pos_map j hw, ?_, hy', ?_⟩
  · rw [map_comp, map_comp, hfac']
  · rw [map_comp]
    exact hv

/-- The normal form of a point of a simplex. -/
noncomputable def normalForm {n : SimplexCategory} (x : X.obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) : Point X :=
  (exists_isNormalForm x z).choose

/-- The normal form is one. -/
theorem isNormalForm_normalForm {n : SimplexCategory} (x : X.obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) : IsNormalForm x z (normalForm x z) :=
  (exists_isNormalForm x z).choose_spec

/-- The point of the realization of a pair. -/
noncomputable def Point.eval (P : Point X) : |X| :=
  toTopSimplexMap (n := ⦋P.dim⦌) P.simplex.1 P.weight

/-- A point lies at its normal form. -/
theorem eval_of_isNormalForm {n : SimplexCategory} {x : X.obj (op n)}
    {z : _root_.stdSimplex ℝ (Fin (n.len + 1))} {P : Point X} (h : IsNormalForm x z P) :
    P.eval = toTopSimplexMap x z := by
  obtain ⟨k, m, _, w, e, _, -, rfl, hy, hv⟩ := h
  rw [Point.eval, ← hv, ← toTopSimplexMap_map, ← toTopSimplexMap_map, hy]

variable (X) in
/-- The cell of a point and the position in it. -/
noncomputable def cell : |X| → Point X :=
  letI : TopologicalSpace (Point X) := ⊤
  ((sSetTopAdj.homEquiv X (TopCat.of (Point X))).symm
    { app := fun n => ↾fun x => (TopCat.toSSetObjEquiv _ _).symm
        ⟨fun z => normalForm (n := n.unop) x z, continuous_top⟩
      naturality := fun n n' f => by
        ext x
        apply (TopCat.toSSetObjEquiv _ _).injective
        ext z
        exact ((isNormalForm_normalForm (X.map f x) z).map f.unop).unique
          (isNormalForm_normalForm x _) }).hom

/-- The cell of a point of a simplex is its normal form. -/
theorem cell_toTopSimplexMap {n : SimplexCategory} (x : X.obj (op n))
    (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    cell X (toTopSimplexMap x z) = normalForm x z := by
  let : TopologicalSpace (Point X) := ⊤
  let F : X ⟶ TopCat.toSSet.obj (TopCat.of (Point X)) :=
    { app := fun n => ↾fun x => (TopCat.toSSetObjEquiv _ _).symm
        ⟨fun z => normalForm (n := n.unop) x z, continuous_top⟩
      naturality := fun n n' f => by
        ext x
        apply (TopCat.toSSetObjEquiv _ _).injective
        ext z
        exact ((isNormalForm_normalForm (X.map f x) z).map f.unop).unique
          (isNormalForm_normalForm x _) }
  have h := sSetTopAdj.homEquiv_unit (f := (sSetTopAdj.homEquiv X _).symm F)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg (fun φ : X ⟶ _ => TopCat.toSSetObjEquiv _ _ (φ.app (op n) x) z) h).symm

/-- The point at the cell of a point is the point. -/
theorem eval_cell (p : |X|) : (cell X p).eval = p := by
  obtain ⟨n, x, z, rfl⟩ := exists_toTopSimplexMap_eq p
  rw [cell_toTopSimplexMap, eval_of_isNormalForm (isNormalForm_normalForm x z)]

/-- The cell of the point at a pair is the pair. -/
theorem cell_eval (P : Point X) : cell X P.eval = P :=
  (cell_toTopSimplexMap _ _).trans ((isNormalForm_normalForm _ _).unique
    ⟨P.dim, 𝟙 _, inferInstance, P.weight, 𝟙 _, inferInstance, P.pos,
      _root_.stdSimplex.map_id_apply _, rfl, _root_.stdSimplex.map_id_apply _⟩)

/-- A point belongs to the realization of a subcomplex exactly when its simplex does. -/
theorem mem_range_toTop_ι {A : X.Subcomplex} {p : |X|} :
    p ∈ range (toTop.map A.ι) ↔ (cell X p).simplex.1 ∈ A.obj (op ⦋(cell X p).dim⦌) := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨n, x, z, rfl⟩ := exists_toTopSimplexMap_eq q
    rw [toTop_map_toTopSimplexMap, cell_toTopSimplexMap]
    obtain ⟨k, m, -, w, e, he, -, -, hy, -⟩ := isNormalForm_normalForm (A.ι.app _ x) z
    obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi e
    have hm : X.map m.op (A.ι.app (op n) x) ∈ A.obj (op ⦋k⦌) := A.map m.op x.2
    rw [hy] at hm
    have h := A.map s.section_.op hm
    rwa [Set.mem_preimage, ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, s.id, op_id,
      X.map_id] at h
  · intro h
    exact ⟨toTopSimplexMap (X := A) (n := ⦋_⦌) ⟨_, h⟩ (cell X p).weight,
      (toTop_map_toTopSimplexMap _ _ _).trans (eval_cell p)⟩

/-- A monomorphism realizes to an injection. -/
theorem injective_toTop_map (f : X ⟶ Y) [Mono f] : Function.Injective (toTop.map f) := by
  intro p q h
  let F (P : Point X) : Point Y :=
    ⟨P.dim, ⟨f.app _ P.simplex.1, (X.nonDegenerate_iff_of_mono f _).2 P.simplex.2⟩, P.weight,
      P.pos⟩
  have hF : ∀ P : Point X, toTop.map f P.eval = (F P).eval := fun P =>
    toTop_map_toTopSimplexMap _ _ _
  have inj : Function.Injective F := by
    rintro ⟨d, ⟨y, hy⟩, v, hv⟩ ⟨d', ⟨y', hy'⟩, v', hv'⟩ e
    simp only [F, Point.mk.injEq] at e
    obtain ⟨rfl, e₁, e₂⟩ := e
    obtain rfl := (mono_iff_injective (f.app _)).1 inferInstance
      (congrArg Subtype.val (eq_of_heq e₁))
    obtain rfl := eq_of_heq e₂
    rfl
  rw [← eval_cell p, ← eval_cell q, hF, hF] at h
  have h' := congrArg (cell Y) h
  rw [cell_eval, cell_eval] at h'
  rw [← eval_cell p, inj h', eval_cell q]

/-- A set is closed when its preimage in every simplex is. -/
theorem isClosed_iff {C : Set |X|} :
    IsClosed C ↔ ∀ (n : SimplexCategory) (x : X.obj (op n)),
      IsClosed ((toTopSimplexMap x : _ → |X|) ⁻¹' C) := by
  refine ⟨fun h n x => h.preimage (toTopSimplexMap x).continuous, fun h => ?_⟩
  rw [← isOpen_compl_iff]
  change IsOpen {p | p ∉ C}
  rw [← continuous_Prop]
  let g : X ⟶ TopCat.toSSet.obj (TopCat.of (ULift.{u} Prop)) :=
    { app := fun n => ↾fun x => (TopCat.toSSetObjEquiv _ _).symm
        ⟨fun z => ULift.up (toTopSimplexMap (n := n.unop) x z ∉ C), continuous_uliftUp.comp
          (continuous_Prop.2 (h n.unop x).isOpen_compl)⟩
      naturality := fun n n' f => by
        ext x
        apply (TopCat.toSSetObjEquiv _ _).injective
        ext z
        exact Iff.of_eq (congrArg (· ∉ C) (toTopSimplexMap_map f.unop x z)) }
  have hg : ∀ p, (sSetTopAdj.homEquiv X _).symm g p = ULift.up (p ∉ C) := fun p => by
    obtain ⟨n, x, z, rfl⟩ := exists_toTopSimplexMap_eq p
    have e := sSetTopAdj.homEquiv_unit (f := (sSetTopAdj.homEquiv X _).symm g)
    rw [Equiv.apply_symm_apply] at e
    exact (congrArg (fun φ : X ⟶ _ => TopCat.toSSetObjEquiv _ _ (φ.app (op n) x) z) e).symm
  exact (continuous_uliftDown.comp ((sSetTopAdj.homEquiv X _).symm g).hom.continuous).congr
    fun p => congrArg ULift.down (hg p)

/-- A monomorphism realizes to a closed embedding. -/
theorem isClosedEmbedding_toTop_map (f : X ⟶ Y) [Mono f] :
    Topology.IsClosedEmbedding (toTop.map f) := by
  refine .of_continuous_injective_isClosedMap (toTop.map f).hom.continuous
    (injective_toTop_map f) fun C hC => isClosed_iff.2 fun n x => ?_
  have e : (toTopSimplexMap x : _ → |Y|) ⁻¹' (toTop.map f '' C) =
      ⋃ (km : Σ k : Fin (n.len + 1), (⦋(k : ℕ)⦌ ⟶ n))
        (y : {y : X.obj (op ⦋(km.1 : ℕ)⦌) // f.app _ y = Y.map km.2.op x}),
        _root_.stdSimplex.map km.2 '' ((toTopSimplexMap y.1 : _ → |X|) ⁻¹' C) := by
    ext z
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨k, m, hm, w, e, he, -, hz, hy, -⟩ := isNormalForm_normalForm x z
      have hmem : (cell Y (toTop.map f p)).simplex.1 ∈
          (Subcomplex.range f).obj (op ⦋(cell Y (toTop.map f p)).dim⦌) := by
        rw [← mem_range_toTop_ι]
        refine ⟨toTop.map (Subfunctor.toRange f) p, ?_⟩
        rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, Subfunctor.toRange_ι]
      rw [h, cell_toTopSimplexMap] at hmem
      obtain ⟨y₀, hy₀⟩ := hmem
      refine ⟨⟨⟨k, Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono m)⟩, m⟩,
        ⟨X.map e.op y₀, ?_⟩, w, ?_, hz⟩
      · rw [NatTrans.naturality_apply, hy₀, hy]
      · rw [show toTopSimplexMap (X.map e.op y₀) w = p from ?_]
        · exact hp
        apply injective_toTop_map f
        rw [h, toTop_map_toTopSimplexMap, NatTrans.naturality_apply, hy₀, ← hy,
          toTopSimplexMap_map, hz]
    · rintro ⟨⟨k, m⟩, ⟨y, hy⟩, w, hw, rfl⟩
      exact ⟨_, hw, by rw [toTop_map_toTopSimplexMap, hy, toTopSimplexMap_map]⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun km => ?_
  have : Subsingleton {y : X.obj (op ⦋(km.1 : ℕ)⦌) // f.app _ y = Y.map km.2.op x} :=
    ⟨fun a b => Subtype.ext ((mono_iff_injective (f.app _)).1 inferInstance (a.2.trans b.2.symm))⟩
  exact isClosed_iUnion_of_finite fun y =>
    ((hC.preimage (toTopSimplexMap y.1).continuous).isCompact.image
    (_root_.stdSimplex.continuous_map _)).isClosed

/-- A simplex meets only finitely many cells. -/
theorem finite_cells_simplex {n : SimplexCategory} (x : X.obj (op n)) :
    (range fun z : _root_.stdSimplex ℝ (Fin (n.len + 1)) =>
      (⟨(normalForm x z).dim, (normalForm x z).simplex⟩ : Σ d, X.nonDegenerate d)).Finite := by
  refine (finite_iUnion fun km : Σ k : Fin (n.len + 1), (⦋(k : ℕ)⦌ ⟶ n) => Set.Subsingleton.finite
    (s := Set.ofPred fun P : Sigma fun d => X.nonDegenerate d =>
      ∃ (e : ⦋(km.1 : ℕ)⦌ ⟶ ⦋P.1⦌) (_ : Epi e),
      X.map km.2.op x = X.map e.op P.2.1) ?_).subset ?_
  · rintro ⟨d, y⟩ ⟨e, he, h⟩ ⟨d', y'⟩ ⟨e', he', h'⟩
    obtain rfl := X.unique_nonDegenerate_dim _ e y rfl e' y' (h.symm.trans h')
    obtain rfl := X.unique_nonDegenerate_simplex _ e y rfl e' y' (h.symm.trans h')
    rfl
  · rintro _ ⟨z, rfl⟩
    obtain ⟨k, m, hm, w, e, he, -, -, hy, -⟩ := isNormalForm_normalForm x z
    exact mem_iUnion.2 ⟨⟨⟨k, Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono m)⟩, m⟩, e, he, hy⟩

/-- A set with at most one point in each cell is closed, and so is each of its subsets. -/
theorem isClosed_of_injOn {S : Set |X|}
    (hS : S.InjOn fun p => (⟨(cell X p).dim, (cell X p).simplex⟩ : Σ d, X.nonDegenerate d)) :
    IsClosed S := by
  refine isClosed_iff.2 fun n x => ?_
  have hfin : ((toTopSimplexMap x : _ → |X|) '' ((toTopSimplexMap x : _ → |X|) ⁻¹' S)).Finite := by
    refine Finite.of_finite_image ((finite_cells_simplex x).subset ?_)
      (hS.mono (image_preimage_subset _ _))
    rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
    exact ⟨z, (congrArg (fun P : Point X => (⟨P.dim, P.simplex⟩ : Σ d, X.nonDegenerate d))
      (cell_toTopSimplexMap x z)).symm⟩
  have e : (toTopSimplexMap x : _ → |X|) ⁻¹' S =
      ⋃ p ∈ (toTopSimplexMap x : _ → |X|) '' ((toTopSimplexMap x : _ → |X|) ⁻¹' S),
        (toTopSimplexMap x : _ → |X|) ⁻¹' {p} := by
    ext z
    simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_image, exists_prop]
    exact ⟨fun h => ⟨_, ⟨z, h, rfl⟩, rfl⟩, fun ⟨p, ⟨z', h, e⟩, e'⟩ => e' ▸ e ▸ h⟩
  rw [e]
  refine hfin.isClosed_biUnion fun p _ => ?_
  obtain ⟨P, rfl⟩ : ∃ P : Point X, P.eval = p := ⟨_, eval_cell p⟩
  have e' : (toTopSimplexMap x : _ → |X|) ⁻¹' {P.eval} =
      ⋃ (km : Σ k : Fin (n.len + 1), (⦋(k : ℕ)⦌ ⟶ n))
        (g : {g : ⦋(km.1 : ℕ)⦌ ⟶ ⦋P.dim⦌ // X.map km.2.op x = X.map g.op P.simplex.1}),
        _root_.stdSimplex.map km.2 '' (_root_.stdSimplex.map g.1 ⁻¹' {P.weight}) := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, mem_image]
    constructor
    · intro h
      have hN := isNormalForm_normalForm x z
      rw [← cell_toTopSimplexMap x z, h, cell_eval] at hN
      obtain ⟨k, m, hm, w, g, -, -, hz, hy, hv⟩ := hN
      exact ⟨⟨⟨k, Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono m)⟩, m⟩, ⟨g, hy⟩, w, hv, hz⟩
    · rintro ⟨⟨k, m⟩, ⟨g, hy⟩, w, hv, rfl⟩
      rw [← toTopSimplexMap_map, hy, toTopSimplexMap_map, hv]
      rfl
  rw [e']
  exact isClosed_iUnion_of_finite fun km => isClosed_iUnion_of_finite fun g =>
    (((isClosed_singleton).preimage (_root_.stdSimplex.continuous_map _)).isCompact.image
      (_root_.stdSimplex.continuous_map _)).isClosed

/-- The points of a realization are closed. -/
instance t1Space : T1Space |X| :=
  ⟨fun p => isClosed_of_injOn (injOn_singleton _ p)⟩

/-- A compact set meets only finitely many cells. -/
theorem finite_cells_of_isCompact {S : Set |X|} (hS : IsCompact S) :
    ((fun p => (⟨(cell X p).dim, (cell X p).simplex⟩ : Σ d, X.nonDegenerate d)) '' S).Finite := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_bijOn S
    fun p => (⟨(cell X p).dim, (cell X p).simplex⟩ : Σ d, X.nonDegenerate d)
  have hc : IsCompact T := hS.of_isClosed_subset (isClosed_of_injOn hT.injOn) hTS
  have : DiscreteTopology T :=
    discreteTopology_iff_forall_isClosed.2 fun Q => isClosed_induced_iff.2 ⟨Subtype.val '' Q,
      isClosed_of_injOn (hT.injOn.mono (Subtype.coe_image_subset _ _)),
      preimage_image_eq Q Subtype.val_injective⟩
  rw [← hT.image_eq]
  exact (hc.finite ⟨‹DiscreteTopology T›⟩).image _

end CobordismProgram.Realization
