import Canon.InfinityCat.SemiInert
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor

/-!
# Tests for semi-inert maps of pointed finite sets

Semi-inert maps are those with fibres of at most one point away from the base point: inert maps,
null maps and injections are semi-inert, the fold of two points is not, and they compose.  Null
maps absorb composition on either side and are the only maps out of `⟨0⟩`; the identity of `⟨1⟩`
is not null.  The nerve of semi-inert maps has the semi-inert maps as vertices and commutative
squares as edges, and the diagonal is a section of both evaluations.
-/

namespace InfinityCat

namespace SemiInertSanity

universe w

open CategoryTheory SSet Simplicial Opposite

variable {l m n : FinPtd.{w}}

/-- Semi-inert maps are those all of whose fibres away from the base point have at most one
point. -/
theorem isSemiInert_iff_subsingleton (f : m ⟶ n) :
    FinPtd.IsSemiInert f ↔ ∀ j, Subsingleton {i // f i = some j} := by
  refine ⟨fun h j => ⟨fun a b => Subtype.ext (h _ _ (a.2.trans b.2.symm) ?_)⟩,
    fun h i i' hii hi => ?_⟩
  · rw [a.2]
    exact Option.some_ne_none j
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
    exact congrArg Subtype.val ((h j).elim ⟨i, hj⟩ ⟨i', hii ▸ hj⟩)

/-- Inert maps are semi-inert. -/
theorem isSemiInert_of_isInert {f : m ⟶ n} (hf : FinPtd.IsInert f) : FinPtd.IsSemiInert f :=
  (isSemiInert_iff_subsingleton f).2 fun j =>
    ⟨fun a b => Subtype.ext ((hf j).unique a.2 b.2)⟩

/-- The maps `ρ^i` are semi-inert. -/
theorem isSemiInert_rho (k : ℕ) (i : Fin k) :
    FinPtd.IsSemiInert (show FinPtd.of.{w} k ⟶ FinPtd.of 1 from
      fun j => if j = i then some (0 : Fin 1) else none) := by
  intro a b _ ha
  by_cases h : a = i <;> simp_all

/-- An injective map which reaches only points other than the base point is semi-inert. -/
theorem isSemiInert_of_injective (g : Fin m.card → Fin n.card) (hg : Function.Injective g) :
    FinPtd.IsSemiInert (show m ⟶ n from fun i => some (g i)) :=
  fun _ _ h _ => hg (Option.some.inj h)

/-- The map that folds two points to one is not semi-inert. -/
theorem not_isSemiInert_fold :
    ¬ FinPtd.IsSemiInert (show FinPtd.of.{w} 2 ⟶ FinPtd.of 1 from fun _ => some (0 : Fin 1)) :=
  fun h => absurd (h (0 : Fin 2) (1 : Fin 2) rfl (Option.some_ne_none _)) (by decide)

/-- Semi-inert maps compose. -/
theorem isSemiInert_comp {f : l ⟶ m} {g : m ⟶ n} (hf : FinPtd.IsSemiInert f)
    (hg : FinPtd.IsSemiInert g) : FinPtd.IsSemiInert (f ≫ g) := by
  intro i i' h hi
  change (f i).bind g = (f i').bind g at h
  change (f i).bind g ≠ none at hi
  cases ha : f i with
  | none => simp [ha] at hi
  | some a =>
    cases hb : f i' with
    | none => simp [ha, hb] at h hi; exact absurd h hi
    | some b =>
      simp only [ha, hb, Option.bind_some] at h hi
      exact hf _ _ (by rw [ha, hb, hg _ _ h hi]) (by rw [ha]; exact Option.some_ne_none a)

/-- A map whose composite with an inert map before it is semi-inert is semi-inert. -/
theorem isSemiInert_of_comp {f : l ⟶ m} {g : m ⟶ n} (hf : FinPtd.IsInert f)
    (hfg : FinPtd.IsSemiInert (f ≫ g)) : FinPtd.IsSemiInert g := by
  intro a b h ha
  obtain ⟨i, hi, -⟩ := hf a
  obtain ⟨i', hi', -⟩ := hf b
  have e : ∀ {i a}, f i = some a → (f ≫ g) i = g a := fun {i a} hia => by
    change (f i).bind g = g a
    rw [hia]; rfl
  obtain rfl : i = i' :=
    hfg i i' ((e hi).trans (h.trans (e hi').symm)) fun hn => ha ((e hi).symm.trans hn)
  exact Option.some.inj (hi.symm.trans hi')

/-- A map followed by a null map is null, and a null map followed by a map is null. -/
theorem isNull_comp {f : l ⟶ m} {g : m ⟶ n} (h : FinPtd.IsNull f ∨ FinPtd.IsNull g) :
    FinPtd.IsNull (f ≫ g) := fun i => by
  change (f i).bind g = none
  rcases h with h | h
  · rw [h i]; rfl
  · cases f i with
    | none => rfl
    | some a => exact h a

/-- Every map out of `⟨0⟩` is null. -/
theorem isNull_of_zero (f : FinPtd.of.{w} 0 ⟶ n) : FinPtd.IsNull f :=
  fun i => i.elim0

/-- The map from two points to the base point is null and semi-inert, but not inert. -/
theorem isNull_zero_two :
    FinPtd.IsNull (show FinPtd.of.{w} 2 ⟶ FinPtd.of 1 from fun _ => none) ∧
      FinPtd.IsSemiInert (show FinPtd.of.{w} 2 ⟶ FinPtd.of 1 from fun _ => none) ∧
        ¬ FinPtd.IsInert (show FinPtd.of.{w} 2 ⟶ FinPtd.of 1 from fun _ => none) :=
  ⟨fun _ => rfl, FinPtd.IsNull.isSemiInert fun _ => rfl,
    fun h => by obtain ⟨i, hi, -⟩ := h (0 : Fin 1); exact Option.some_ne_none _ hi.symm⟩

/-- The map `⟨2⟩ ⟶ ⟨1⟩` that sends one point to the point and the other to the base point is
not null. -/
theorem not_isNull_rho :
    ¬ FinPtd.IsNull (show FinPtd.of.{w} 2 ⟶ FinPtd.of 1 from
      fun j => if j = (0 : Fin 2) then some (0 : Fin 1) else none) :=
  fun h => absurd ((if_pos rfl).symm.trans (h (0 : Fin 2))) (Option.some_ne_none _)

/-- The identity of `⟨1⟩` is not null. -/
theorem not_isNull_id : ¬ FinPtd.IsNull (𝟙 (FinPtd.of.{w} 1)) :=
  fun h => Option.some_ne_none _ (h (0 : Fin 1))

/-! ### The simplicial set of semi-inert maps -/

/-- The vertex of a semi-inert map. -/
def vertexOf (f : m ⟶ n) (hf : FinPtd.IsSemiInert f) : semiInertArrows.{w} _⦋0⦌ :=
  ComposableArrows.mk₀ (FinPtd.SemiInertArrow.mk f hf)

/-- The vertices are exactly the semi-inert maps, with their source and target. -/
theorem vertices_eq (s : semiInertArrows.{w} _⦋0⦌) :
    ∃ (m n : FinPtd.{w}) (f : m ⟶ n) (hf : FinPtd.IsSemiInert f), s = vertexOf f hf ∧
      semiInertArrows.source.app _ s = ComposableArrows.mk₀ m ∧
      semiInertArrows.target.app _ s = ComposableArrows.mk₀ n := by
  obtain ⟨⟨⟨a, b, f⟩, hf⟩, rfl⟩ := ComposableArrows.mk₀_surjective s
  exact ⟨a, b, f, hf, rfl, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩

/-- Every commutative square between semi-inert maps is an edge. -/
theorem exists_edge {m' n' : FinPtd.{w}} {f : m ⟶ n} {f' : m' ⟶ n'} (hf : FinPtd.IsSemiInert f)
    (hf' : FinPtd.IsSemiInert f') (u : m ⟶ m') (v : n ⟶ n') (h : u ≫ f' = f ≫ v) :
    ∃ e : semiInertArrows.{w} _⦋1⦌,
      semiInertArrows.source.app _ e = ComposableArrows.mk₁ u ∧
      semiInertArrows.target.app _ e = ComposableArrows.mk₁ v :=
  ⟨ComposableArrows.mk₁ (show FinPtd.SemiInertArrow.mk f hf ⟶ FinPtd.SemiInertArrow.mk f' hf'
      from ObjectProperty.homMk (Arrow.homMk u v h)),
    nerveMap_app_mk₁ _ _, nerveMap_app_mk₁ _ _⟩

/-- The squares of an edge commute. -/
theorem edge_comm (e : semiInertArrows.{w} _⦋1⦌) :
    (e.map (homOfLE (Fin.zero_le 1))).hom.left ≫ (e.obj 1).obj.hom =
      (e.obj 0).obj.hom ≫ (e.map (homOfLE (Fin.zero_le 1))).hom.right :=
  (e.map (homOfLE (Fin.zero_le 1))).hom.w

/-- No edge into the identity of `⟨1⟩` lies over the fold of two points and the identity of
`⟨1⟩`: its first vertex would be the fold, which is not semi-inert. -/
theorem not_exists_edge_fold :
    ¬ ∃ e : semiInertArrows.{w} _⦋1⦌,
      semiInertArrows.source.app _ e = ComposableArrows.mk₁
        (show FinPtd.of.{w} 2 ⟶ FinPtd.of 1 from fun _ => some (0 : Fin 1)) ∧
      semiInertArrows.target.app _ e = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{w} 1)) ∧
      semiInertArrows.δ 0 e = semiInertArrows.diagonal.app _ (NFin.pt.{w} 1) := by
  rintro ⟨e, h₁, h₂, h₀⟩
  obtain ⟨X, Y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : Y = FinPtd.SemiInertArrow.mk (𝟙 (FinPtd.of.{w} 1)) (FinPtd.isSemiInert_id _) :=
    congrArg (fun z : ComposableArrows FinPtd.SemiInertArrow.{w} 0 => z.left) h₀
  obtain ⟨⟨a, b, f⟩, hf⟩ := X
  obtain rfl : a = FinPtd.of.{w} 2 :=
    congrArg (fun z : ComposableArrows FinPtd.{w} 1 => z.obj 0) h₁
  obtain rfl : b = FinPtd.of.{w} 1 :=
    congrArg (fun z : ComposableArrows FinPtd.{w} 1 => z.obj 0) h₂
  have hu : g.hom.left = fun _ => some (0 : Fin 1) := by
    have h := Functor.congr_hom ((nerveMap_app_mk₁ _ g).symm.trans h₁)
      (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
  have hv : g.hom.right = 𝟙 (FinPtd.of.{w} 1) := by
    have h := Functor.congr_hom ((nerveMap_app_mk₁ _ g).symm.trans h₂)
      (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _))
  have hw : ∀ i, f i = some (0 : Fin 1) := fun i => by
    have h' : (g.hom.left i).bind (𝟙 (FinPtd.of.{w} 1) : FinPtd.of 1 ⟶ FinPtd.of 1) =
        (f i).bind g.hom.right := congrFun (Arrow.w g.hom) i
    rw [hu, hv] at h'
    cases hfi : f i with
    | none => rw [hfi] at h'; exact nomatch h'
    | some c => exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  exact not_isSemiInert_fold ((funext hw : f = fun _ => some (0 : Fin 1)) ▸ hf)

/-- The diagonal is a section of both evaluations. -/
theorem diagonal_comp_source_target :
    semiInertArrows.diagonal.{w} ≫ semiInertArrows.source = 𝟙 _ ∧
      semiInertArrows.diagonal.{w} ≫ semiInertArrows.target = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- A vertex is null exactly when its map is null. -/
theorem vertexOf_mem_null_iff (f : m ⟶ n) (hf : FinPtd.IsSemiInert f) :
    vertexOf f hf ∈ semiInertArrows.null.obj (op ⦋0⦌) ↔ FinPtd.IsNull f :=
  ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- Null vertices correspond to pairs of pointed finite sets: between any two there is exactly
one. -/
theorem existsUnique_null_vertex (m n : FinPtd.{w}) :
    ∃! s : semiInertArrows.{w} _⦋0⦌, s ∈ semiInertArrows.null.obj (op ⦋0⦌) ∧
      semiInertArrows.source.app _ s = ComposableArrows.mk₀ m ∧
      semiInertArrows.target.app _ s = ComposableArrows.mk₀ n := by
  refine ⟨vertexOf (fun _ => none) (FinPtd.IsNull.isSemiInert fun _ => rfl),
    ⟨fun _ _ => rfl, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩, ?_⟩
  rintro s ⟨hs, h₁, h₂⟩
  obtain ⟨⟨⟨a, b, f⟩, hf⟩, rfl⟩ := ComposableArrows.mk₀_surjective s
  obtain rfl : a = m := congrArg (fun z : ComposableArrows FinPtd.{w} 0 => z.obj 0) h₁
  obtain rfl : b = n := congrArg (fun z : ComposableArrows FinPtd.{w} 0 => z.obj 0) h₂
  obtain rfl : f = fun _ => none := funext (hs (0 : Fin 1))
  rfl

/-- The identity of `⟨1⟩` is a vertex outside the null maps. -/
theorem diagonal_pt_one_notMem_null :
    semiInertArrows.diagonal.app _ (NFin.pt.{w} 1) ∉ semiInertArrows.null.obj (op ⦋0⦌) :=
  fun h => not_isNull_id (h (0 : Fin 1))

end SemiInertSanity

end InfinityCat
