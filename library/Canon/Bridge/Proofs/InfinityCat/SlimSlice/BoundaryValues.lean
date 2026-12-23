import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The values on the boundary of a join given by a boundary of the slim slice

A map from the boundary of `Δ[n]` to the slim slice under a diagram gives values on the boundary
of the joins of the simplices of the shape with `⦋n⦌`: on a map into such a join that misses a
vertex `i` on the right, the value of the face opposite `i`, and the diagram on a map into the
left part.  This does not depend on the missed vertex.

## Main definitions and results

* `InfinityCat.slimSlice.boundaryValue`: the value.
* `InfinityCat.slimSlice.boundaryValue_eq`: it is the value of every simplex of the boundary
  through whose join the map factors.
* `InfinityCat.slimSlice.boundaryData`: the values, as a `Canon.RelativeJoin.Boundary`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.slimSlice

open Canon.RelativeJoin

variable {K Y : SSet.{u}} {p : K ⟶ Y} {n : ℕ} (s : (∂Δ[n] : SSet.{u}) ⟶ slimSlice p)

/-- A map to `⦋n⦌` that misses a vertex. -/
def Misses {b : SimplexCategory} (θ : b ⟶ ⦋n⦌) : Prop := ∃ i, ∀ t, θ.toOrderHom t ≠ i

/-- A map that misses a vertex, as a simplex of the boundary. -/
def Misses.simplex {b : SimplexCategory} {θ : b ⟶ ⦋n⦌} (h : Misses θ) :
    (∂Δ[n] : SSet.{u}).obj (op b) :=
  ⟨stdSimplex.objEquiv.symm θ, fun hs ↦ h.elim fun i hi ↦ (hs i).elim fun t ht ↦ hi t ht⟩

/-- A composite with a map that misses a vertex misses it. -/
theorem Misses.comp {b c : SimplexCategory} {θ : b ⟶ ⦋n⦌} (h : Misses θ) (g : c ⟶ b) :
    Misses (g ≫ θ) :=
  h.imp fun _ hi t ↦ hi (g.toOrderHom t)

/-- The family of the boundary at a map that misses a vertex. -/
noncomputable def faceFamily {m : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (h : Misses θ) :
    K ⟶ joinShift m Y :=
  family (s.app _ h.simplex)

/-- The families of the boundary are compatible. -/
theorem faceFamily_comp {l m : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (h : Misses θ)
    (φ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌) :
    faceFamily s (φ ≫ θ) (h.comp φ) = restrictRight φ (faceFamily s θ h) :=
  (congrArg (fun x ↦ family (s.app (op ⦋l⦌) x))
      (show (h.comp φ).simplex = (∂Δ[n] : SSet.{u}).map φ.op h.simplex from
        Subtype.ext (stdSimplex.objEquiv.injective (by
          show stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm (φ ≫ θ)) =
            φ ≫ stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm θ)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])))).trans
    (congrArg (fun x : (slimSlice p) _⦋l⦌ ↦ family x) (NatTrans.naturality_apply s φ.op h.simplex))

/-- The families of the boundary at equal maps are equal. -/
theorem faceFamily_congr {m : ℕ} {θ θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌} (e : θ = θ')
    (h : Misses θ) : faceFamily s θ h = faceFamily s θ' (e ▸ h) := by
  subst e
  rfl

/-- All vertices of a map into a join are on the left. -/
def IsAllLeft {a b : SimplexCategory} (y : b ⟶ joinObj n a) : Prop :=
  ∀ t, ∃ i, y.toOrderHom t = left i

/-- A map into the left part of a join is the inclusion after a map. -/
theorem IsAllLeft.exists_eq {a b : SimplexCategory} {y : b ⟶ joinObj n a} (h : IsAllLeft y) :
    ∃ w : b ⟶ a, y = w ≫ leftIncl n a := by
  choose w hw using h
  refine ⟨SimplexCategory.Hom.mk ⟨w, fun t t' htt ↦ ?_⟩, Canon.RelativeJoin.hom_ext hw⟩
  have := y.toOrderHom.monotone htt
  rw [hw t, hw t'] at this
  exact this

/-- A map into the boundary of a join is all on the left or hits a vertex on the right. -/
theorem isAllLeft_or_exists_right {a b : SimplexCategory} (y : b ⟶ joinObj n a) :
    IsAllLeft y ∨ ∃ t j, y.toOrderHom t = right j := by
  by_cases h : IsAllLeft y
  · exact Or.inl h
  obtain ⟨t, ht⟩ := not_forall.1 h
  obtain ⟨i, hi⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := n) (y.toOrderHom t)
  · exact absurd ⟨i, hi⟩ ht
  · exact Or.inr ⟨t, j, hj⟩

/-- If a map into the join of a simplex with the target of `θ` is a composite with the join with
`θ`, it misses on the right what `θ` misses. -/
theorem ne_right_of_factor {a b : SimplexCategory} {l : ℕ} {θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋n⦌}
    (z : b ⟶ joinObj l a) {i : Fin (n + 1)} (hi : ∀ t, θ.toOrderHom t ≠ i)
    (t : Fin (b.len + 1)) : (z ≫ joinMapRight a θ).toOrderHom t ≠ right i := by
  show (joinMapRight a θ).toOrderHom (z.toOrderHom t) ≠ _
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := l) (z.toOrderHom t)
  · rw [hj, joinMapRight_left]
    exact left_ne_right _ _
  · rw [hj, joinMapRight_right]
    exact fun e ↦ hi j (right_injective e)

/-- On an all-left map the value through every simplex of the boundary is that of the diagram. -/
theorem map_faceFamily_of_isAllLeft {a b : SimplexCategory} {l : ℕ}
    (θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋n⦌) (h : Misses θ) (z : b ⟶ joinObj l a) (w : b ⟶ a)
    (hz : z ≫ joinMapRight a θ = w ≫ leftIncl n a) (κ : K.obj (op a)) :
    Y.map z.op ((faceFamily s θ h).app (op a) κ) = Y.map w.op (p.app (op a) κ) := by
  have e : z = w ≫ leftIncl l a := Canon.RelativeJoin.hom_ext fun t ↦ by
    have ht : (joinMapRight a θ).toOrderHom (z.toOrderHom t) = left (w.toOrderHom t) :=
      congrArg (fun f : b ⟶ joinObj n a ↦ f.toOrderHom t) hz
    show z.toOrderHom t = left (w.toOrderHom t)
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := l) (z.toOrderHom t)
    · rw [hj, joinMapRight_left] at ht
      rw [hj]
      exact congrArg left (Fin.ext (Fin.mk.inj_iff.1 ht))
    · rw [hj, joinMapRight_right] at ht
      exact absurd ht.symm (left_ne_right _ _)
  subst e
  refine (Y.map_comp_apply _ _ _).trans (congrArg (Y.map w.op) ?_)
  exact family_left (s.app _ h.simplex) (op a) κ

/-- A map into a join that misses a vertex on the right is fixed by a map that fixes the other
vertices. -/
theorem comp_joinMapRight_eq_self {a b : SimplexCategory} {y : b ⟶ joinObj n a}
    {φ : (⦋n⦌ : SimplexCategory) ⟶ ⦋n⦌}
    (h : ∀ t j, y.toOrderHom t = right j → φ.toOrderHom j = j) :
    y ≫ joinMapRight a φ = y :=
  Canon.RelativeJoin.hom_ext fun t ↦ by
    show (joinMapRight a φ).toOrderHom (y.toOrderHom t) = y.toOrderHom t
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := n) (y.toOrderHom t)
    · rw [hj, joinMapRight_left]
    · rw [hj, joinMapRight_right, h t j hj]

/-- Two simplices of the boundary through whose joins a map factors give the same value. -/
theorem map_faceFamily_eq {a b : SimplexCategory} {y : b ⟶ joinObj n a} {l l' : ℕ}
    {θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋n⦌} {θ' : (⦋l'⦌ : SimplexCategory) ⟶ ⦋n⦌}
    (h : Misses θ) (h' : Misses θ') {z : b ⟶ joinObj l a} {z' : b ⟶ joinObj l' a}
    (hz : z ≫ joinMapRight a θ = y) (hz' : z' ≫ joinMapRight a θ' = y) (κ : K.obj (op a)) :
    Y.map z.op ((faceFamily s θ h).app (op a) κ) =
      Y.map z'.op ((faceFamily s θ' h').app (op a) κ) := by
  obtain hl | ⟨t₀, j₀, ht₀⟩ := isAllLeft_or_exists_right y
  · obtain ⟨w, rfl⟩ := hl.exists_eq
    rw [map_faceFamily_of_isAllLeft s θ h z w hz, map_faceFamily_of_isAllLeft s θ' h' z' w hz']
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  obtain _ | m := n
  · exact absurd (congrArg (fun k : Fin 1 ↦ (right k : Fin (a.len + 0 + 1 + 1)))
      (Subsingleton.elim (α := Fin 1) j₀ i)) (fun e ↦ (hz ▸ ne_right_of_factor z hi t₀) (ht₀.trans e))
  -- the value through the face opposite a missed vertex
  have red : ∀ {l : ℕ} {θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + 1⦌} (h : Misses θ) {i : Fin (m + 2)}
      (hi : ∀ t, θ.toOrderHom t ≠ i) {z : b ⟶ joinObj l a} (_ : z ≫ joinMapRight a θ = y),
      Y.map z.op ((faceFamily s θ h).app (op a) κ) =
        Y.map (y ≫ joinMapRight a (retraction i)).op
          ((faceFamily s (SimplexCategory.δ i) ⟨i, Fin.succAbove_ne i⟩).app (op a) κ) := by
    intro l θ h i hi z hz
    have e : θ = (θ ≫ retraction i) ≫ SimplexCategory.δ i :=
      Canon.RelativeJoin.hom_ext fun t ↦ (retraction_δ_apply (hi t)).symm
    rw [faceFamily_congr s e, faceFamily_comp, restrictRight_app, ← hz, Category.assoc,
      ← joinMapRight_comp, op_comp]
    exact (Y.map_comp_apply _ _ _).symm
  refine (red ⟨i, hi⟩ hi hz).trans (Eq.trans ?_ (red ⟨j, hj⟩ hj hz').symm)
  by_cases hij : i = j
  · subst hij
    rfl
  obtain ⟨c, rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left (Ne.symm hij)
  obtain _ | m := m
  · have hyi : (right j₀ : Fin (a.len + 1 + 1 + 1)) ≠ right i :=
      ht₀ ▸ hz ▸ ne_right_of_factor z hi t₀
    have hyj : (right j₀ : Fin (a.len + 1 + 1 + 1)) ≠ right (i.succAbove c) :=
      ht₀ ▸ hz' ▸ ne_right_of_factor z' hj t₀
    have key : ∀ x u v : Fin 2, x ≠ u → x ≠ v → u ≠ v → False := by decide
    exact (key j₀ i (i.succAbove c) (fun e ↦ hyi (congrArg right e))
      (fun e ↦ hyj (congrArg right e)) hij).elim
  have hmem : ∀ t, (SimplexCategory.δ c ≫ SimplexCategory.δ i).toOrderHom t ≠ i.succAbove c :=
    fun t h ↦ Fin.succAbove_ne c t (Fin.succAbove_right_injective h)
  have hd : Misses (SimplexCategory.δ c ≫ SimplexCategory.δ i) := ⟨_, hmem⟩
  have hy : (y ≫ joinMapRight a (retraction i ≫ retraction c)) ≫
      joinMapRight a (SimplexCategory.δ c ≫ SimplexCategory.δ i) = y := by
    rw [Category.assoc, ← joinMapRight_comp]
    refine comp_joinMapRight_eq_self fun t k hk ↦ ?_
    have hki : k ≠ i := fun e ↦ (hz ▸ ne_right_of_factor z hi t) (e ▸ hk)
    have hkc : k ≠ i.succAbove c := fun e ↦ (hz' ▸ ne_right_of_factor z' hj t) (e ▸ hk)
    show i.succAbove (c.succAbove ((retraction c).toOrderHom ((retraction i).toOrderHom k))) = k
    have hrc : (retraction i).toOrderHom k ≠ c := fun e ↦
      hkc ((retraction_δ_apply hki).symm.trans (congrArg i.succAbove e))
    rw [show c.succAbove ((retraction c).toOrderHom ((retraction i).toOrderHom k)) =
      (retraction i).toOrderHom k from retraction_δ_apply hrc]
    exact retraction_δ_apply hki
  exact (red hd (fun t ↦ Fin.succAbove_ne i _) hy).symm.trans (red hd hmem hy)

/-- There is one value through all simplices of the boundary, which is that of the diagram on a
map into the left part. -/
theorem exists_boundaryValue {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj n a)
    (hy : MissesRight y) : ∃ v : Y.obj (op b),
      (∀ (w : b ⟶ a), y = w ≫ leftIncl n a → v = Y.map w.op (p.app (op a) κ)) ∧
      ∀ (l : ℕ) (θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋n⦌) (h : Misses θ) (z : b ⟶ joinObj l a),
        z ≫ joinMapRight a θ = y → v = Y.map z.op ((faceFamily s θ h).app (op a) κ) := by
  obtain hl | ⟨t₀, j₀, ht₀⟩ := isAllLeft_or_exists_right y
  · obtain ⟨w, rfl⟩ := hl.exists_eq
    refine ⟨Y.map w.op (p.app (op a) κ), fun w' e ↦ ?_, fun l θ h z hz ↦
      (map_faceFamily_of_isAllLeft s θ h z w hz κ).symm⟩
    have : w = w' := Canon.RelativeJoin.hom_ext fun t ↦ Fin.ext (Fin.mk.inj_iff.1
      (congrArg (fun f : b ⟶ joinObj n a ↦ f.toOrderHom t) e))
    rw [this]
  obtain ⟨i, hi⟩ := hy
  obtain _ | m := n
  · exact absurd (congrArg (fun k : Fin 1 ↦ (right k : Fin (a.len + 0 + 1 + 1)))
      (Subsingleton.elim (α := Fin 1) j₀ i)) (fun e ↦ hi t₀ (ht₀.trans e))
  have hfac : (y ≫ joinMapRight a (retraction i)) ≫ joinMapRight a (SimplexCategory.δ i) = y := by
    rw [Category.assoc, ← joinMapRight_comp]
    exact comp_joinMapRight_eq_self fun t k hk ↦
      retraction_δ_apply fun e ↦ hi t (hk.trans (congrArg right e))
  refine ⟨Y.map (y ≫ joinMapRight a (retraction i)).op
    ((faceFamily s (SimplexCategory.δ i) ⟨i, Fin.succAbove_ne i⟩).app (op a) κ),
    fun w e ↦ ?_, fun l θ h z hz ↦ map_faceFamily_eq s _ h hfac hz κ⟩
  exact absurd (ht₀.symm.trans (congrArg (fun f : b ⟶ joinObj (m + 1) a ↦ f.toOrderHom t₀) e))
    (left_ne_right _ _).symm

/-- The value of a boundary of the slim slice on a map into the boundary of a join. -/
noncomputable def boundaryValue {a b : SimplexCategory} (κ : K.obj (op a))
    (y : b ⟶ joinObj n a) (hy : MissesRight y) : Y.obj (op b) :=
  (exists_boundaryValue s κ y hy).choose

/-- On a map into the left part the value is that of the diagram. -/
theorem boundaryValue_left {a b : SimplexCategory} (κ : K.obj (op a)) (w : b ⟶ a)
    (hy : MissesRight (w ≫ leftIncl n a)) :
    boundaryValue s κ (w ≫ leftIncl n a) hy = Y.map w.op (p.app (op a) κ) :=
  (exists_boundaryValue s κ _ hy).choose_spec.1 w rfl

/-- The value is that of every simplex of the boundary through whose join the map factors. -/
theorem boundaryValue_eq {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj n a)
    (hy : MissesRight y) {l : ℕ} (θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋n⦌) (h : Misses θ)
    (z : b ⟶ joinObj l a) (hz : z ≫ joinMapRight a θ = y) :
    boundaryValue s κ y hy = Y.map z.op ((faceFamily s θ h).app (op a) κ) :=
  (exists_boundaryValue s κ y hy).choose_spec.2 l θ h z hz

/-- A map into the boundary of a join is in the left part or factors through the join with a
simplex of the boundary. -/
theorem exists_left_or_factor {a b : SimplexCategory} (y : b ⟶ joinObj n a)
    (hy : MissesRight y) : (∃ w : b ⟶ a, y = w ≫ leftIncl n a) ∨
      ∃ (l : ℕ) (θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋n⦌) (_ : Misses θ) (z : b ⟶ joinObj l a),
        z ≫ joinMapRight a θ = y := by
  obtain hl | ⟨t₀, j₀, ht₀⟩ := isAllLeft_or_exists_right y
  · exact Or.inl hl.exists_eq
  obtain ⟨i, hi⟩ := hy
  obtain _ | m := n
  · exact absurd (congrArg (fun k : Fin 1 ↦ (right k : Fin (a.len + 0 + 1 + 1)))
      (Subsingleton.elim (α := Fin 1) j₀ i)) (fun e ↦ hi t₀ (ht₀.trans e))
  refine Or.inr ⟨m, SimplexCategory.δ i, ⟨i, Fin.succAbove_ne i⟩,
    y ≫ joinMapRight a (retraction i), ?_⟩
  rw [Category.assoc, ← joinMapRight_comp]
  exact comp_joinMapRight_eq_self fun t k hk ↦
    retraction_δ_apply fun e ↦ hi t (hk.trans (congrArg right e))

/-- The values on the boundary of the joins given by a boundary of the slim slice. -/
noncomputable def boundaryData : Boundary K Y n where
  val κ y hy := boundaryValue s κ y hy
  val_comp {a b b'} κ y hy g := by
    obtain ⟨w, rfl⟩ | ⟨l, θ, h, z, rfl⟩ := exists_left_or_factor y hy
    · have hy' : MissesRight ((g ≫ w) ≫ leftIncl n a) := by
        rw [Category.assoc]
        exact hy.comp g
      have e : boundaryValue s κ (g ≫ w ≫ leftIncl n a) (hy.comp g) =
          boundaryValue s κ ((g ≫ w) ≫ leftIncl n a) hy' := by
        congr 1
      rw [e, boundaryValue_left, boundaryValue_left, op_comp]
      exact Y.map_comp_apply _ _ _
    · rw [boundaryValue_eq s κ _ _ θ h (g ≫ z) (Category.assoc _ _ _),
        boundaryValue_eq s κ _ _ θ h z rfl, op_comp]
      exact Y.map_comp_apply _ _ _
  val_map {a a' b} f κ y hy := by
    obtain ⟨w, rfl⟩ | ⟨l, θ, h, z, rfl⟩ := exists_left_or_factor y hy
    · have e : (w ≫ leftIncl n a) ≫ joinMap n f = (w ≫ f) ≫ leftIncl n a' := by
        rw [Category.assoc, leftIncl_comp, ← Category.assoc]
      rw [boundaryValue_left]
      refine Eq.trans ?_ ((boundaryValue_left s κ (w ≫ f) (e ▸ hy.comp_joinMap f)).symm.trans
        (by congr 1; exact e.symm))
      rw [NatTrans.naturality_apply p f.op κ, op_comp]
      exact (Y.map_comp_apply _ _ _).symm
    · rw [boundaryValue_eq s _ _ _ θ h z rfl,
        boundaryValue_eq s κ _ _ θ h (z ≫ joinMap l f) (by
          rw [Category.assoc, joinMapRight_joinMap, Category.assoc]),
        NatTrans.naturality_apply (faceFamily s θ h) f.op κ, op_comp]
      exact (Y.map_comp_apply _ _ _).symm

end InfinityCat.slimSlice
