/-
The cells of a geometric realisation.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Point
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.CompactOpen

/-!
# The cells of the realisation of a simplicial set

Every point of the realisation is the image, under the characteristic map of exactly one
nondegenerate simplex, of exactly one interior point; the realisation has the final topology for
the characteristic maps of its nondegenerate simplices.

* `SSet.existsUnique_interiorPoint`: the normal form of a point.
* `SSet.continuous_iff_simplexMap`, `SSet.isClosed_iff_simplexMap`, `SSet.isOpen_iff_simplexMap`:
  the topology.
* `SSet.continuous_prod_iff_simplexMap`: maps out of the product with a locally compact space.
* `SSet.existsUnique_desc`: maps given on the nondegenerate simplices.
* `SSet.cellDim`: the dimension of the cell of a point.
-/

noncomputable section

universe u v w

open CategoryTheory Simplicial Opposite Limits

namespace SSet

variable {X Y : SSet.{u}}

/-- A map of finite ordinals that is injective pushes barycentric coordinates forward
injectively. -/
theorem stdSimplex_map_injective {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Injective f) :
    Function.Injective (_root_.stdSimplex.map f :
      _root_.stdSimplex ℝ (Fin (m + 1)) → _root_.stdSimplex ℝ (Fin (n + 1))) := by
  classical
  have key : ∀ (s : _root_.stdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 1)),
      _root_.stdSimplex.map f s (f j) = s j := by
    intro s j
    rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine (Finset.sum_eq_single j (fun a ha hne => ?_) (fun h => ?_))
    · exact absurd (hf (Finset.mem_filter.1 ha).2) hne
    · exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)).elim
  intro s s' h
  refine _root_.stdSimplex.ext (funext fun j => ?_)
  rw [← key s j, h, key s' j]

/-- The coordinates pushed forward along a map are positive exactly at the images of the positive
coordinates. -/
theorem stdSimplex_map_pos_iff {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (s : _root_.stdSimplex ℝ (Fin (m + 1))) (i : Fin (n + 1)) :
    0 < _root_.stdSimplex.map f s i ↔ ∃ j, f j = i ∧ 0 < s j := by
  classical
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_pos_iff_of_nonneg fun j _ => _root_.stdSimplex.zero_le s j]
  simp

/-- Every point of a simplex is an interior point of exactly one face. -/
theorem exists_interior_face {n : ℕ} (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    ∃ (k : ℕ) (i : ⦋k⦌ ⟶ ⦋n⦌) (w : _root_.stdSimplex ℝ (Fin (k + 1))),
      StrictMono i ∧ (∀ j, 0 < w j) ∧ _root_.stdSimplex.map i w = t := by
  classical
  let S := Finset.univ.filter fun j => 0 < t j
  have hne : S.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := fun j => t j) (by rw [_root_.stdSimplex.sum_eq_one]; exact one_ne_zero)
    exact ⟨j, Finset.mem_filter.2
      ⟨Finset.mem_univ j, lt_of_le_of_ne (_root_.stdSimplex.zero_le t j) hj.symm⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by have := hne.card_pos; omega⟩
  let e := S.orderEmbOfFin hk
  have hsum : ∑ j, t (e j) = 1 := by
    have h1 : ∑ j, t (e j) = ∑ j ∈ S, t j := by
      have hS : Finset.univ.map e.toEmbedding = S := Finset.map_orderEmbOfFin_univ S hk
      conv_rhs => rw [← hS, Finset.sum_map]
      rfl
    rw [h1, Finset.sum_filter_of_ne fun j _ hj =>
      lt_of_le_of_ne (_root_.stdSimplex.zero_le t j) hj.symm, _root_.stdSimplex.sum_eq_one]
  let w : _root_.stdSimplex ℝ (Fin (k + 1)) :=
    ⟨fun j => t (e j), fun j => _root_.stdSimplex.zero_le t (e j), hsum⟩
  refine ⟨k, SimplexCategory.mkHom e.toOrderHom, w, e.strictMono,
    fun j => (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S hk j)).2,
    _root_.stdSimplex.ext (funext fun i => ?_)⟩
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases hi : i ∈ S
  · obtain ⟨j, rfl⟩ : ∃ j, e j = i := by
      have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
    refine (Finset.sum_eq_single j (fun a ha hne => ?_) (fun h => ?_)).trans rfl
    · exact absurd (e.injective (Finset.mem_filter.1 ha).2) hne
    · exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)).elim
  · have h0 : t i = 0 := le_antisymm
      (not_lt.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩))
      (_root_.stdSimplex.zero_le t i)
    refine (Finset.sum_eq_zero fun a ha => ?_).trans h0.symm
    exact absurd ((Finset.mem_filter.1 ha).2 ▸ Finset.orderEmbOfFin_mem S hk a) hi

/-- The face of which a point is an interior point is unique. -/
theorem interior_face_unique {n k k' : ℕ} (i : ⦋k⦌ ⟶ ⦋n⦌) (i' : ⦋k'⦌ ⟶ ⦋n⦌)
    (w : _root_.stdSimplex ℝ (Fin (k + 1))) (w' : _root_.stdSimplex ℝ (Fin (k' + 1)))
    (hi : StrictMono i) (hi' : StrictMono i')
    (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j)
    (h : _root_.stdSimplex.map i w = _root_.stdSimplex.map i' w') :
    ∃ hk : k = k', (hk ▸ i = i') ∧ (hk ▸ w = w') := by
  have hrange : Set.range i = Set.range i' := by
    ext a
    have h1 := stdSimplex_map_pos_iff i w a
    have h2 := stdSimplex_map_pos_iff i' w' a
    rw [h] at h1
    exact ⟨fun ⟨j, hj⟩ => (h2.1 (h1.2 ⟨j, hj, hw j⟩)).imp fun _ hb => hb.1,
      fun ⟨j, hj⟩ => (h1.1 (h2.2 ⟨j, hj, hw' j⟩)).imp fun _ hb => hb.1⟩
  have hk : k = k' := by
    have h1 := congrArg Nat.card (congrArg Set.Elem hrange)
    rw [Nat.card_range_of_injective hi.injective, Nat.card_range_of_injective hi'.injective] at h1
    simpa using h1
  subst hk
  have hii : i = i' := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ ((hi.range_inj hi').1 hrange))
  subst hii
  exact ⟨rfl, rfl, stdSimplex_map_injective hi.injective h⟩

/-- The normal form of a point of a simplex of a simplicial set: the face of which it is an
interior point, the nondegenerate simplex under that face, and the image of the point. -/
theorem exists_normalForm {n : ℕ} (σ : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    ∃ (k m : ℕ) (i : ⦋k⦌ ⟶ ⦋n⦌) (e : ⦋k⦌ ⟶ ⦋m⦌) (w : _root_.stdSimplex ℝ (Fin (k + 1)))
      (y : X.nonDegenerate m), StrictMono i ∧ Epi e ∧ (∀ j, 0 < w j) ∧
        _root_.stdSimplex.map i w = t ∧ X.map i.op σ = X.map e.op y.1 := by
  obtain ⟨k, i, w, hi, hw, hiw⟩ := exists_interior_face t
  obtain ⟨m, e, he, y, hy⟩ := X.exists_nonDegenerate (X.map i.op σ)
  exact ⟨k, m, i, e, w, y, hi, he, hw, hiw, hy⟩

/-- An epimorphism of finite ordinals pushes interior points to interior points. -/
theorem stdSimplex_map_pos_of_epi {k m : ℕ} (e : ⦋k⦌ ⟶ ⦋m⦌) [Epi e]
    {w : _root_.stdSimplex ℝ (Fin (k + 1))} (hw : ∀ j, 0 < w j) (a : Fin (m + 1)) :
    0 < _root_.stdSimplex.map e w a := by
  rw [stdSimplex_map_pos_iff]
  obtain ⟨j, hj⟩ := (SimplexCategory.epi_iff_surjective.1 ‹Epi e›) a
  exact ⟨j, hj, hw j⟩

/-- A chosen normal form of the point `t` of the simplex `σ`. -/
def normalPoint {n : ℕ} (σ : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    Σ m : ℕ, X.nonDegenerate m × _root_.stdSimplex ℝ (Fin (m + 1)) :=
  ⟨(exists_normalForm σ t).choose_spec.choose,
    (exists_normalForm σ t).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    _root_.stdSimplex.map
      (exists_normalForm σ t).choose_spec.choose_spec.choose_spec.choose.toOrderHom
      (exists_normalForm σ t).choose_spec.choose_spec.choose_spec.choose_spec.choose⟩

/-- Any normal form is the chosen one. -/
theorem normalPoint_eq {n k m : ℕ} (σ : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1)))
    (i : ⦋k⦌ ⟶ ⦋n⦌) (e : ⦋k⦌ ⟶ ⦋m⦌) [Epi e] (w : _root_.stdSimplex ℝ (Fin (k + 1)))
    (y : X.nonDegenerate m) (hi : StrictMono i) (hw : ∀ j, 0 < w j)
    (hiw : _root_.stdSimplex.map i w = t) (hy : X.map i.op σ = X.map e.op y.1) :
    normalPoint σ t = ⟨m, y, _root_.stdSimplex.map e w⟩ := by
  have key : ∀ (k' m' : ℕ) (i' : ⦋k'⦌ ⟶ ⦋n⦌) (e' : ⦋k'⦌ ⟶ ⦋m'⦌)
      (w' : _root_.stdSimplex ℝ (Fin (k' + 1))) (y' : X.nonDegenerate m'),
      StrictMono i' → Epi e' → (∀ j, 0 < w' j) →
        _root_.stdSimplex.map i' w' = t → X.map i'.op σ = X.map e'.op y'.1 →
          (⟨m', y', _root_.stdSimplex.map e' w'⟩ :
            Σ m : ℕ, X.nonDegenerate m × _root_.stdSimplex ℝ (Fin (m + 1))) =
          ⟨m, y, _root_.stdSimplex.map e w⟩ := by
    intro k' m' i' e' w' y' hi' he' hw' hiw' hy'
    obtain ⟨hk, h1, h2⟩ := interior_face_unique i' i w' w hi' hi hw' hw (hiw'.trans hiw.symm)
    subst hk
    subst h1 h2
    have hm : m' = m := X.unique_nonDegenerate_dim _ e' y' hy' e y hy
    subst hm
    have hyy : y' = y := X.unique_nonDegenerate_simplex _ e' y' hy' e y hy
    subst hyy
    have hee : e' = e := X.unique_nonDegenerate_map _ e' y' hy' e y' hy
    subst hee
    rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    (exists_normalForm σ t).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact key _ _ _ _ _ _ h1 h2 h3 h4 h5

/-- An interior point of a nondegenerate simplex is its own normal form. -/
theorem normalPoint_of_pos {n : ℕ} (y : X.nonDegenerate n)
    (t : _root_.stdSimplex ℝ (Fin (n + 1))) (ht : ∀ j, 0 < t j) :
    normalPoint y.1 t = ⟨n, y, t⟩ := by
  rw [normalPoint_eq y.1 t (𝟙 _) (𝟙 _) t y strictMono_id ht
    (_root_.stdSimplex.map_id_apply t) rfl]
  exact congrArg (fun s => (⟨n, y, s⟩ : Σ m : ℕ, X.nonDegenerate m ×
    _root_.stdSimplex ℝ (Fin (m + 1)))) (_root_.stdSimplex.map_id_apply t)

/-- The affine map of a composite is the composite of the affine maps. -/
theorem stdSimplex_map_comp {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌)
    (s : _root_.stdSimplex ℝ (Fin (a + 1))) :
    _root_.stdSimplex.map (f ≫ g) s = _root_.stdSimplex.map g (_root_.stdSimplex.map f s) :=
  (_root_.stdSimplex.map_comp_apply f g s).symm

/-- The normal form is compatible with the identifications of the realisation. -/
theorem normalPoint_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : X _⦋n⦌)
    (t : _root_.stdSimplex ℝ (Fin (m + 1))) :
    normalPoint (X.map f.op σ) t = normalPoint σ (_root_.stdSimplex.map f t) := by
  obtain ⟨k', i', w', hi', hw', hiw'⟩ := exists_interior_face t
  let g := Limits.factorThruImage (i' ≫ f)
  let i := Limits.image.ι (i' ≫ f)
  obtain ⟨k, hk⟩ : ∃ k, Limits.image (i' ≫ f) = ⦋k⦌ :=
    ⟨(Limits.image (i' ≫ f)).len, rfl⟩
  let g' : ⦋k'⦌ ⟶ ⦋k⦌ := g ≫ eqToHom hk
  let i₀ : ⦋k⦌ ⟶ ⦋n⦌ := eqToHom hk.symm ≫ i
  have hgi : g' ≫ i₀ = i' ≫ f := by
    simp only [g', i₀, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, g, i,
      Limits.image.fac]
  have hg : Epi g' := by infer_instance
  have hi₀ : Mono i₀ := by infer_instance
  obtain ⟨d, e, he, y, hy⟩ := X.exists_nonDegenerate (X.map i₀.op σ)
  have hy' : X.map i'.op (X.map f.op σ) = X.map (g' ≫ e).op y.1 := by
    rw [← Functor.map_comp_apply, ← op_comp, ← hgi, op_comp, Functor.map_comp_apply, hy,
      ← Functor.map_comp_apply, ← op_comp]
  have hs : StrictMono i₀ :=
    i₀.toOrderHom.monotone.strictMono_of_injective (SimplexCategory.mono_iff_injective.1 hi₀)
  rw [normalPoint_eq (X.map f.op σ) t i' (g' ≫ e) w' y hi' hw' hiw' hy',
    normalPoint_eq σ _ i₀ e (_root_.stdSimplex.map g' w') y hs
      (stdSimplex_map_pos_of_epi g' hw') ?_ hy]
  · rw [stdSimplex_map_comp]
  · rw [← hiw', ← stdSimplex_map_comp, ← stdSimplex_map_comp, hgi]

/-- The characteristic maps are the unit of the adjunction with the singular simplicial set. -/
theorem toSSetObjEquiv_homEquiv {Z : TopCat.{u}} (h : SSet.toTop.obj X ⟶ Z) {n : ℕ} (σ : X _⦋n⦌)
    (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    Z.toSSetObjEquiv (op ⦋n⦌) ((sSetTopAdj.homEquiv X Z h).app (op ⦋n⦌) σ) t =
      h (simplexMap σ t) := by
  rw [Adjunction.homEquiv_unit]
  change h (ConcreteCategory.hom (((sSetTopAdj.unit.app X).app (op ⦋n⦌) σ).down) (ULift.up t)) = _
  rw [sSetTopAdj_unit_app_app_down]
  rfl

/-- Two nondegenerate simplices and interior points give the same point of the realisation only
if they are equal. -/
theorem eq_of_simplexMap_eq {n n' : ℕ} (y : X.nonDegenerate n) (y' : X.nonDegenerate n')
    (t : _root_.stdSimplex ℝ (Fin (n + 1))) (t' : _root_.stdSimplex ℝ (Fin (n' + 1)))
    (ht : ∀ j, 0 < t j) (ht' : ∀ j, 0 < t' j) (h : simplexMap y.1 t = simplexMap y'.1 t') :
    (⟨n, y, t⟩ : Σ m : ℕ, X.nonDegenerate m × _root_.stdSimplex ℝ (Fin (m + 1))) =
      ⟨n', y', t'⟩ := by
  let _ : TopologicalSpace (Σ m : ℕ, X.nonDegenerate m × _root_.stdSimplex ℝ (Fin (m + 1))) := ⊤
  let P : TopCat.{u} :=
    TopCat.of (Σ m : ℕ, X.nonDegenerate m × _root_.stdSimplex ℝ (Fin (m + 1)))
  let η : X ⟶ TopCat.toSSet.obj P :=
    { app := fun m => TypeCat.ofHom fun σ =>
        (P.toSSetObjEquiv m).symm ⟨fun s => normalPoint (n := m.unop.len) σ s, continuous_top⟩
      naturality := fun a b f => by
        ext σ
        apply (P.toSSetObjEquiv b).injective
        refine ContinuousMap.ext fun s => ?_
        exact normalPoint_map (m := b.unop.len) (n := a.unop.len) f.unop σ s }
  have key : ∀ (m : ℕ) (σ : X _⦋m⦌) (s : _root_.stdSimplex ℝ (Fin (m + 1))),
      (sSetTopAdj.homEquiv X P).symm η (simplexMap σ s) = normalPoint σ s := by
    intro m σ s
    rw [← toSSetObjEquiv_homEquiv, Equiv.apply_symm_apply]
    rfl
  rw [← normalPoint_of_pos y t ht, ← normalPoint_of_pos y' t' ht', ← key, ← key, h]

/-- Every point of the realisation is the image of an interior point of exactly one
nondegenerate simplex. -/
theorem existsUnique_interiorPoint (x : SSet.toTop.obj X) :
    ∃! p : Σ n : ℕ, X.nonDegenerate n × _root_.stdSimplex ℝ (Fin (n + 1)),
      (∀ i, 0 < p.2.2 i) ∧ simplexMap p.2.1.1 p.2.2 = x := by
  obtain ⟨n, σ, t, rfl⟩ := exists_simplexMap_eq x
  obtain ⟨k, m, i, e, w, y, hi, he, hw, hiw, hy⟩ := exists_normalForm σ t
  have hpos : ∀ j, 0 < _root_.stdSimplex.map e w j := stdSimplex_map_pos_of_epi e hw
  have hval : simplexMap y.1 (_root_.stdSimplex.map e w) = simplexMap σ t := by
    rw [← simplexMap_map, ← hy, simplexMap_map, hiw]
  refine ⟨⟨m, y, _root_.stdSimplex.map e w⟩, ⟨hpos, hval⟩, ?_⟩
  rintro ⟨m', y', v⟩ ⟨hv, hv'⟩
  exact eq_of_simplexMap_eq y' y v _ hv hpos (hv'.trans hval.symm)

/-- The dimension of the cell of a point of the realisation. -/
def cellDim (x : SSet.toTop.obj X) : ℕ :=
  (existsUnique_interiorPoint x).choose.1

/-- Every point is an interior point of a nondegenerate simplex of the dimension of its cell. -/
theorem exists_cell (x : SSet.toTop.obj X) :
    ∃ (y : X.nonDegenerate (cellDim x)) (t : _root_.stdSimplex ℝ (Fin (cellDim x + 1))),
      (∀ i, 0 < t i) ∧ simplexMap y.1 t = x :=
  ⟨_, _, (existsUnique_interiorPoint x).choose_spec.1⟩

/-- The dimension of the cell of an interior point of a nondegenerate simplex. -/
theorem cellDim_simplexMap {n : ℕ} (y : X.nonDegenerate n)
    (t : _root_.stdSimplex ℝ (Fin (n + 1))) (ht : ∀ i, 0 < t i) :
    cellDim (simplexMap y.1 t) = n := by
  obtain ⟨y', t', ht', h⟩ := exists_cell (simplexMap y.1 t)
  exact congrArg Sigma.fst (eq_of_simplexMap_eq y' y t' t ht' ht h)

/-- A point of a simplex of dimension `n` lies in a cell of dimension at most `n`. -/
theorem cellDim_simplexMap_le {n : ℕ} (σ : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    cellDim (simplexMap σ t) ≤ n := by
  obtain ⟨k, m, i, e, w, y, hi, he, hw, hiw, hy⟩ := exists_normalForm σ t
  rw [← hiw, ← simplexMap_map, hy, simplexMap_map,
    cellDim_simplexMap y _ (stdSimplex_map_pos_of_epi e hw)]
  exact (SimplexCategory.len_le_of_epi e).trans (by simpa using Fintype.card_le_of_injective _ hi.injective)

/-- A boundary point of a simplex of dimension `n` lies in a cell of dimension below `n`. -/
theorem cellDim_simplexMap_lt {n : ℕ} (σ : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1)))
    (ht : ∃ j, t j = 0) : cellDim (simplexMap σ t) < n := by
  obtain ⟨k, i, w, hi, hw, hiw⟩ := exists_interior_face t
  have hkn : k < n := by
    by_contra hle
    obtain ⟨j, hj⟩ := ht
    have hsurj : Function.Surjective i := by
      have hle' : k ≤ n := by simpa using Fintype.card_le_of_injective _ hi.injective
      obtain rfl : k = n := by omega
      exact (Finite.injective_iff_surjective (f := (i : Fin (k + 1) → Fin (k + 1)))).1
        hi.injective
    obtain ⟨a, rfl⟩ := hsurj j
    have := (stdSimplex_map_pos_iff i w (i a)).2 ⟨a, rfl, hw a⟩
    rw [hiw, hj] at this
    exact lt_irrefl _ this
  rw [← hiw, ← simplexMap_map]
  exact lt_of_le_of_lt (cellDim_simplexMap_le _ _) hkn

/-- Every characteristic map factors through that of a nondegenerate simplex. -/
theorem exists_nonDegenerate_simplexMap {n : ℕ} (σ : X _⦋n⦌) :
    ∃ (m : ℕ) (e : ⦋n⦌ ⟶ ⦋m⦌) (y : X.nonDegenerate m),
      (simplexMap σ : _root_.stdSimplex ℝ (Fin (n + 1)) → SSet.toTop.obj X) =
        simplexMap y.1 ∘ _root_.stdSimplex.map e := by
  obtain ⟨m, e, -, y, hy⟩ := X.exists_nonDegenerate σ
  exact ⟨m, e, y, funext fun t => by rw [hy, simplexMap_map]; rfl⟩

/-- A set in the realisation is closed if its preimages in the nondegenerate simplices are. -/
theorem isClosed_iff_simplexMap {C : Set (SSet.toTop.obj X)} :
    IsClosed C ↔ ∀ n (σ : X.nonDegenerate n), IsClosed (simplexMap σ.1 ⁻¹' C) := by
  refine ⟨fun hC n σ => hC.preimage (simplexMap σ.1).continuous, fun hC => ?_⟩
  let _ : TopologicalSpace (ULift.{u} Prop) := TopologicalSpace.coinduced ULift.up sierpinskiSpace
  let S : TopCat.{u} := TopCat.of (ULift.{u} Prop)
  have hcont : ∀ n (σ : X _⦋n⦌), Continuous fun t => (ULift.up (simplexMap σ t ∉ C) : S) := by
    intro n σ
    obtain ⟨m, e, y, hy⟩ := exists_nonDegenerate_simplexMap σ
    refine continuous_coinduced_rng.comp (continuous_Prop.2 ?_)
    have : IsClosed (simplexMap σ ⁻¹' C) := by
      rw [show simplexMap σ ⁻¹' C = _root_.stdSimplex.map e ⁻¹' (simplexMap y.1 ⁻¹' C)
        from congrArg (fun f => f ⁻¹' C) hy]
      exact (hC m y).preimage (_root_.stdSimplex.continuous_map _)
    exact this.isOpen_compl
  let η : X ⟶ TopCat.toSSet.obj S :=
    { app := fun m => TypeCat.ofHom fun σ =>
        (S.toSSetObjEquiv m).symm ⟨fun s => ULift.up (simplexMap (n := m.unop.len) σ s ∉ C),
          hcont m.unop.len σ⟩
      naturality := fun a b f => by
        ext σ
        apply (S.toSSetObjEquiv b).injective
        refine ContinuousMap.ext fun s => ?_
        exact congrArg ULift.up (propext (by
          have := simplexMap_map (m := b.unop.len) (n := a.unop.len) f.unop σ s
          exact Iff.of_eq (congrArg (fun z => z ∉ C) this))) }
  let h := (sSetTopAdj.homEquiv X S).symm η
  have key : ∀ x, ULift.down (h x) = (x ∉ C) := by
    intro x
    obtain ⟨n, σ, t, rfl⟩ := exists_simplexMap_eq x
    rw [show h (simplexMap σ t) = (ULift.up (simplexMap σ t ∉ C) : S) from by
      rw [← toSSetObjEquiv_homEquiv, Equiv.apply_symm_apply]; rfl]
  have hopen : IsOpen {x | ULift.down (h x)} := by
    refine IsOpen.preimage (t := Set.ofPred fun p : S => ULift.down p) h.hom.continuous ?_
    refine isOpen_coinduced.2 ?_
    convert isOpen_singleton_true using 1
    ext p
    exact ⟨fun hp => eq_true hp, fun hp => of_eq_true hp⟩
  rw [← isOpen_compl_iff]
  simpa [key, Set.compl_def] using hopen

/-- A set in the realisation is open if its preimages in the nondegenerate simplices are. -/
theorem isOpen_iff_simplexMap {U : Set (SSet.toTop.obj X)} :
    IsOpen U ↔ ∀ n (σ : X.nonDegenerate n), IsOpen (simplexMap σ.1 ⁻¹' U) := by
  simp only [← isClosed_compl_iff, isClosed_iff_simplexMap, Set.preimage_compl]

/-- A map out of the realisation is continuous if it is continuous on the nondegenerate
simplices. -/
theorem continuous_iff_simplexMap {Z : Type v} [TopologicalSpace Z] {F : SSet.toTop.obj X → Z} :
    Continuous F ↔ ∀ n (σ : X.nonDegenerate n), Continuous (F ∘ simplexMap σ.1) := by
  refine ⟨fun hF n σ => hF.comp (simplexMap σ.1).continuous, fun hF => continuous_def.2 fun s hs => ?_⟩
  exact isOpen_iff_simplexMap.2 fun n σ => hs.preimage (hF n σ)

/-- A map out of the product of the realisation with a locally compact space is continuous if it
is continuous on the products with the nondegenerate simplices. -/
theorem continuous_prod_iff_simplexMap {L : Type v} {Z : Type w} [TopologicalSpace L]
    [LocallyCompactSpace L] [TopologicalSpace Z] {F : SSet.toTop.obj X × L → Z} :
    Continuous F ↔ ∀ n (σ : X.nonDegenerate n),
      Continuous fun p : _root_.stdSimplex ℝ (Fin (n + 1)) × L => F (simplexMap σ.1 p.1, p.2) := by
  refine ⟨fun hF n σ => hF.comp ((simplexMap σ.1).continuous.prodMap continuous_id), fun hF => ?_⟩
  have hslice : ∀ x, Continuous fun l => F (x, l) := by
    intro x
    obtain ⟨n, σ, t, rfl⟩ := exists_simplexMap_eq x
    obtain ⟨m, e, y, hy⟩ := exists_nonDegenerate_simplexMap σ
    rw [hy]
    exact (hF m y).comp (continuous_const.prodMk continuous_id)
  have hG : Continuous fun x => (⟨fun l => F (x, l), hslice x⟩ : C(L, Z)) :=
    continuous_iff_simplexMap.2 fun n σ =>
      ContinuousMap.continuous_of_continuous_uncurry _ (hF n σ)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, hG⟩

/-- A map out of the realisation is given by a family on the nondegenerate simplices that is
compatible with their faces. -/
theorem existsUnique_desc {Z : Type v} [TopologicalSpace Z]
    (F : ∀ n, X.nonDegenerate n → C(_root_.stdSimplex ℝ (Fin (n + 1)), Z))
    (hF : ∀ (n m k : ℕ) (σ : X.nonDegenerate n) (f : ⦋m⦌ ⟶ ⦋n⦌) (e : ⦋m⦌ ⟶ ⦋k⦌)
      (τ : X.nonDegenerate k), X.map f.op σ.1 = X.map e.op τ.1 →
        ∀ t, F n σ (_root_.stdSimplex.map f t) =
          F k τ (_root_.stdSimplex.map e t)) :
    ∃! G : C(SSet.toTop.obj X, Z), ∀ n (σ : X.nonDegenerate n) t,
      G (simplexMap σ.1 t) = F n σ t := by
  choose y t ht hyt using exists_cell (X := X)
  have key : ∀ n (σ : X.nonDegenerate n) s,
      F _ (y (simplexMap σ.1 s)) (t (simplexMap σ.1 s)) = F n σ s := by
    intro n σ s
    obtain ⟨k, m, i, e, w, τ, hi, he, hw, hiw, hy⟩ := exists_normalForm σ.1 s
    have hnf := eq_of_simplexMap_eq (y (simplexMap σ.1 s)) τ (t (simplexMap σ.1 s))
      (_root_.stdSimplex.map e w) (ht _) (stdSimplex_map_pos_of_epi e hw)
      (by rw [hyt, ← simplexMap_map, ← hy, simplexMap_map, hiw])
    have : F _ (y (simplexMap σ.1 s)) (t (simplexMap σ.1 s)) =
        F m τ (_root_.stdSimplex.map e w) :=
      congrArg (fun p : Σ m : ℕ, X.nonDegenerate m × _root_.stdSimplex ℝ (Fin (m + 1)) =>
        F p.1 p.2.1 p.2.2) hnf
    rw [this, ← hF n k m σ i e τ hy w, hiw]
  refine ⟨⟨fun x => F _ (y x) (t x), continuous_iff_simplexMap.2 fun n σ => ?_⟩, key, ?_⟩
  · exact (F n σ).continuous.congr fun s => (key n σ s).symm
  · intro G hG
    ext x
    conv_lhs => rw [← hyt x]
    exact hG _ _ _

end SSet
