import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.TailSlice
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Comparison with a universal apex inside the class

A vertex of the slim slice under a diagram in a full subcategory of a differential graded nerve
is a cocone, and so gives a cocone with last vertices in the nerve.  If the apex `T` of such a
cocone is universal for the class and lies in it, a further vertex of the slim slice has a tail,
an edge out of `T`, and it collapses to a colimit cocone exactly when that edge is invertible.

## Main definitions and results

* `InfinityCat.DGNerve.TopCocone.ofVertex`: the cocone of a vertex of the slim slice.
* `InfinityCat.DGNerve.isStronglyInitial_collapseMap_iff_isInvertibleEdge`: the criterion.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex Canon.RelativeJoin

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C}
  {K : SSet.{max u v}} {p : K ⟶ (objectsIn k P : SSet.{max u v})}

/-- The cocone of a vertex of the slim slice, with the object of the vertex as apex. -/
def TopCocone.ofVertex (s : (slimSlice p) _⦋0⦌) :
    TopCocone (p ≫ (objectsIn k P).ι) (((slimSlice.apex s).1 : Simplex k C 0).obj 0) where
  simplex {a} κ := ((slimSlice.family s).app (op ⦋a⦌) κ).1
  last {a} κ := by
    have h := congrFun (congrArg Simplex.obj (congrArg Subtype.val
      (slimSlice.family_right s (op ⦋a⦌) κ))) 0
    exact h
  map_castSucc {a} κ := by
    refine Eq.trans ?_ (congrArg Subtype.val (slimSlice.family_left s (op ⦋a⦌) κ))
    exact congrArg (Simplex.map _) (OrderHom.ext _ _ (funext fun w => rfl))
  map_extendLast {a b} f κ := by
    refine Eq.trans ?_ (family_natural s f κ).symm
    refine congrArg (Simplex.map _) (OrderHom.ext _ _ (funext fun w => Fin.ext ?_))
    show ((extendLast f w : Fin (a + 1 + 1)) : ℕ) =
      ((joinHom (n := 0) (m := 0) f OrderHom.id : _ →o Fin (a + 0 + 1 + 1)) w : ℕ)
    have hwlt := w.isLt
    show (dite ((w : ℕ) < b + 1) (fun h => (f ⟨w, h⟩).castSucc) fun _ => Fin.last (a + 1)).val =
      (dite ((w : ℕ) < b + 1) (fun h => joinLeft a 0 (f ⟨w, h⟩))
        fun _ => joinRight a 0 ⟨(w : ℕ) - (b + 1), by omega⟩).val
    by_cases hw : (w : ℕ) < b + 1
    · rw [dif_pos hw, dif_pos hw]
      rfl
    · rw [dif_neg hw, dif_neg hw]
      show a + 1 = a + 1 + ((w : ℕ) - (b + 1))
      omega

variable {T : C} {c : TopCocone (p ≫ (objectsIn k P).ι) T}

/-- Restriction along the identity. -/
theorem Simplex.map_self {N : ℕ} (x : Simplex k C N) : x.map OrderHom.id = x :=
  Simplex.ext_of_f rfl HEq.rfl

/-- An identity is an edge of extension. -/
theorem isExtensionEdge_id (T V : C) :
    IsExtensionEdge (EnrichedDGCategory.id (k := k) T) V := by
  refine ⟨fun q y => ⟨y, EnrichedDGCategory.comp_id (k := k) q y⟩,
    fun q q' q'' _ _ z hz _ => ⟨0, ?_, ?_⟩⟩
  · rw [map_zero, LinearMap.zero_apply]
  · rw [map_zero, ← (EnrichedDGCategory.comp_id (k := k) q' z).symm.trans hz]

/-- The tail of a vertex of the slim slice, as an edge of the full subcategory. -/
def IsTail.edge (hT : T ∈ P) {s : (slimSlice p) _⦋0⦌} {y : Simplex k C 1} (h : IsTail c s y) :
    (objectsIn k P : SSet.{max u v}) _⦋1⦌ :=
  ⟨y, (mem_objectsIn_iff y).2 (Fin.cases (h.1 ▸ hT) h.obj_succ_mem)⟩

/-- The map `0, 0, 1`. -/
def repeatFirst : Fin (2 + 1) →o Fin (1 + 1) :=
  ⟨fun w => if (w : ℕ) < 2 then 0 else 1, fun a b h => by
    have h' : (a : ℕ) ≤ b := h
    dsimp only
    split_ifs
    exacts [le_rfl, Fin.zero_le _, absurd (by omega) ‹¬ (a : ℕ) < 2›, le_rfl]⟩

/-- **Colimit cocones under a diagram with a universal apex in the class.**  A vertex of the slim
slice collapses to a strongly initial vertex exactly when its tail is invertible. -/
theorem isStronglyInitial_collapseMap_iff_isInvertibleEdge
    [Quasicategory (objectsIn k P : SSet.{max u v})] (hc : c.IsUniversal P) (hT : T ∈ P)
    {s : (slimSlice p) _⦋0⦌} {y : Simplex k C 1} (hs : IsTail c s y) :
    IsStronglyInitial ((slimSlice.collapseMap p).app _ s) ↔
      SSet.IsInvertibleEdge (X := (objectsIn k P : SSet.{max u v})) (hs.edge hT) := by
  let y₂ : Simplex k C 2 := y.map repeatFirst
  have h₀ : y₂.obj 0 = T := hs.1
  obtain ⟨Z, hZ⟩ := exists_of_tail (p := p) (c := c) y₂ h₀ fun j => by
    fin_cases j
    · exact hs.1 ▸ hT
    · exact hs.obj_succ_mem 0
  let s₀ := (slimSlice p).δ 1 Z
  have htail₀ : IsTail c s₀ (y₂.map (extendFirst (SimplexCategory.δ 1).toOrderHom)) :=
    hZ.map (SimplexCategory.δ 1)
  have h₁ : (slimSlice p).δ 0 Z = s := by
    refine (hZ.map (SimplexCategory.δ 0)).eq_left ?_
    convert hs using 1
    refine (Simplex.map_map y repeatFirst _).trans ((congrArg y.map (a₂ := OrderHom.id) ?_).trans (Simplex.map_self y))
    exact OrderHom.ext _ _ (funext fun w => by fin_cases w <;> rfl)
  have hinit : IsStronglyInitial s₀ := by
    refine isStronglyInitial_of_isExtensionEdge hc (R := T)
      (e := EnrichedDGCategory.id (k := k) T) (fun V _ => isExtensionEdge_id T V) htail₀ ?_ ?_
    · exact hs.1
    · have hch : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin (1 + 1)) :=
        ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
      rw [rawValue_map y₂ _ hch, rawValue_map y repeatFirst (hch.map _)]
      have hch0 : IsChain (n := 1) 0 0 (Fin.elim0 : Fin 0 → Fin (1 + 1)) :=
        ⟨le_rfl, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
      refine (rawValue_heq rfl rfl (i' := 0) (j' := 0) (c' := Fin.elim0) rfl rfl fun t => t.elim0).trans ?_
      rw [rawValue_eq y hch0, y.f_self]
      exact congr_arg_heq (fun X => EnrichedDGCategory.id (k := k) X) hs.1
  let Φ := slimSlice.collapseMap p
  let e : Edge (Φ.app _ s₀) (Φ.app _ s) :=
    (Edge.mk Z rfl h₁ : Edge s₀ s).map Φ
  have hH := slimSlice.isStronglyInitial_collapseMap hinit
  have he : SSet.IsInvertibleEdge (X := (objectsIn k P : SSet.{max u v}))
      (e.map (altSlice.forget p)).edge ↔
        SSet.IsInvertibleEdge (X := (objectsIn k P : SSet.{max u v})) (hs.edge hT) := by
    refine iff_of_eq (congrArg _ ?_)
    show (altSlice.forget p).app (op ⦋1⦌) (Φ.app (op ⦋1⦌) Z) = hs.edge hT
    refine ((congrArg SSet.yonedaEquiv (slimSlice.collapseMap_app_snd Z)).trans
      (Equiv.apply_symm_apply _ _)).trans (Subtype.ext ?_)
    refine hZ.2.1.symm.trans ((Simplex.map_map y repeatFirst _).trans
      ((congrArg y.map (a₂ := OrderHom.id) ?_).trans (Simplex.map_self y)))
    exact OrderHom.ext _ _ (funext fun w => by fin_cases w <;> rfl)
  rw [← he, ← isInvertibleEdge_iff_edge]
  exact ⟨fun h => (hH.isInvertibleEdge h e).map _,
    fun h => hH.of_invertible_forget e h⟩

end InfinityCat.DGNerve
