import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.Properties.Lift

/-!
# Families of single cubes

Every family of unions of cubes receives the rectilinear morphism from the family of all its cubes,
one to a member, that puts them back in their unions.  Composition with it is bijective on the
rectilinear morphisms out of families of single cubes, continuously in a parameter.

## Main results

* `FactorizationHomology.RectFam.isExact_unionHom`,
  `FactorizationHomology.RectFam.exists_isExact_rect`.
* `FactorizationHomology.RectFam.exists_singles`,
  `FactorizationHomology.RectFam.existsUnique_sComp_of_isExact`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite Topology

noncomputable section

namespace FactorizationHomology.RectFam

variable {n : ℕ}

/-- The morphism to the unions of cubes is exact. -/
theorem isExact_unionHom {m l : ℕ} {k : Fin m → ℕ} {α : Fin m → Option (Fin l)} {N : Fin l → ℕ}
    (e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃ Fin (N j)) :
    FrFam.Hom.IsExact (unionHom.{w} (n := n) e).1 := by
  intro j
  have hu : ∀ i : {i // α i = some j},
      (unionHom.{w} (n := n) e).1.1 i.1 = Sum.inr ⟨j, Emb1.inclCubes (e j) i⟩ := fun i =>
    unionSlot_of_some e i.2
  have hiff : ∀ i, FrFam.Hom.index (unionHom.{w} (n := n) e).1 i = some j ↔ α i = some j :=
    fun i => by rw [index_unionHom]; exact Iff.rfl
  have he : ∀ i : {i // FrFam.Hom.index (unionHom.{w} (n := n) e).1 i = some j},
      FrFam.Hom.emb (unionHom.{w} (n := n) e).1 i.2 =
      Emb1.inclCubes (e j) ⟨i.1, (hiff i.1).1 i.2⟩ := fun i =>
    FrFam.Hom.emb_eq _ (hu ⟨i.1, (hiff i.1).1 i.2⟩)
  have h := Emb1.isUnion_inclCubes (n := n) (e j)
  refine ⟨FrFam.Hom.disjoint_emb _, fun q => ?_, fun i => ?_⟩
  · obtain ⟨⟨i, hi⟩, p, hp⟩ := h.exists_map_eq q
    exact ⟨⟨i, (hiff i).2 hi⟩, p, by rw [he]; exact hp⟩
  · rw [he]
    exact h.hasSmoothInverse _

/-- Over every map of pointed sets a family of unions of cubes has an exact rectilinear morphism,
strictly coCartesian among these families, to a family of unions of cubes. -/
theorem exists_isExact_rect (a : RectFam.{w} n) {l : ℕ} (α : Fin a.1.card → Option (Fin l)) :
    ∃ (N : Fin l → ℕ) (f : a ⟶ cubes N), FrFam.Hom.index f.1 = α ∧
      FrFam.Hom.IsExact f.1 ∧ CoherentNerve.IsStrictlyCoCartesian (index.{w} n) f := by
  obtain ⟨m, k, rfl⟩ := exists_eq_cubes a
  have e : ∀ j, (Σ i : {i : Fin m // α i = some j}, Fin (k i.1)) ≃
      Fin (Nat.card (Σ i : {i : Fin m // α i = some j}, Fin (k i.1))) :=
    fun j => Finite.equivFin _
  exact ⟨_, unionHom e, index_unionHom e, isExact_unionHom e, isStrictlyCoCartesian_unionHom e⟩

/-- Over a family of unions of cubes lies the family of their cubes, one to a member, with an
exact morphism along which rectilinearity is reflected. -/
theorem exists_singles (a : RectFam.{w} n) :
    ∃ (b : RectFam.{w} n) (u : b ⟶ a), (∀ p, b.1.piece p = Sum.inl 1) ∧
      (∀ p, FrFam.Hom.index u.1 p ≠ none) ∧ FrFam.Hom.IsExact u.1 ∧
      CoherentNerve.IsStrictlyCoCartesian (index.{w} n) u ∧
      ∀ (c : RectFam.{w} n) (x : c.1 ⟶ b.1),
        FrFam.Hom.IsRectilinear (x ≫ u.1) → FrFam.Hom.IsRectilinear x := by
  obtain ⟨m, k, rfl⟩ := exists_eq_cubes a
  let φ := Finite.equivFin (Σ i, Fin (k i))
  let α : Fin (Nat.card (Σ i, Fin (k i))) → Option (Fin m) := fun p => some (φ.symm p).1
  have hα : ∀ i c, α (φ ⟨i, c⟩) = some i := fun i c => by simp [α]
  let e : ∀ j, (Σ _ : {p // α p = some j}, Fin 1) ≃ Fin (k j) := fun j =>
    (Equiv.ofBijective (fun c => (⟨⟨φ ⟨j, c⟩, hα j c⟩, 0⟩ : Σ _ : {p // α p = some j}, Fin 1))
      ⟨fun c c' h => eq_of_heq (Sigma.mk.inj
          (φ.injective (congrArg (fun q => q.1.1) h))).2,
        fun ⟨⟨p, hp⟩, z⟩ => by
          obtain ⟨⟨i, c⟩, rfl⟩ := φ.surjective p
          obtain rfl := Option.some_injective _ ((hα i c).symm.trans hp)
          obtain rfl := Subsingleton.elim z 0
          exact ⟨c, rfl⟩⟩).symm
  refine ⟨cubes fun _ => 1, unionHom (k := fun _ => 1) (α := α) (N := k) e, fun p => rfl,
    fun p => by rw [index_unionHom]; exact Option.some_ne_none _,
    isExact_unionHom (k := fun _ => 1) (α := α) (N := k) e,
    isStrictlyCoCartesian_unionHom (k := fun _ => 1) (α := α) (N := k) e, fun c x hx i => ?_⟩
  obtain ⟨m', k', rfl⟩ := exists_eq_cubes c
  have hi := hx i
  rw [FrFam.comp_val] at hi
  rcases hs : x.1 i with v | ⟨p, ε⟩
  · exact trivial
  rw [hs] at hi
  have hcomp := FrFam.Slot.comp_inr_inr (Y := cubesFam.{w} (n := n) fun _ => 1)
    (Z := cubesFam.{w} (n := n) k)
    (unionHom.{w} (n := n) (k := fun _ => 1) (α := α) (N := k) e).1.1 p ε
    (unionSlot_of_some.{w} (n := n) (k := fun _ => 1) (α := α) (N := k) e (i := p)
      (j := (φ.symm p).1) rfl)
  replace hi := hcomp ▸ hi
  obtain ⟨-, hc⟩ := isRectPair_iff.1 hi
  refine isRectPair_iff.2 ⟨ε.injective_map, fun q => ?_⟩
  obtain ⟨j, ρ, hρ⟩ := hc q
  refine ⟨0, ρ, fun y => ⟨?_, fun t => (one_mul _).symm.trans ((hρ y).2 t)⟩⟩
  refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _) ?_
  have h := congrArg Prod.snd (hρ y).1
  exact h

/-- Composition with an exact morphism that forgets no member and reflects rectilinearity is
bijective on the simplices of morphisms out of a family of single cubes. -/
theorem existsUnique_sComp_of_isExact {c b a : RectFam.{w} n} {u : b ⟶ a}
    (hc : ∀ p, c.1.piece p = Sum.inl 1) (hne : ∀ p, FrFam.Hom.index u.1 p ≠ none)
    (hu : FrFam.Hom.IsExact u.1)
    (hr : ∀ x : c.1 ⟶ b.1, FrFam.Hom.IsRectilinear (x ≫ u.1) → FrFam.Hom.IsRectilinear x)
    {d : SimplexCategoryᵒᵖ} (z : (SimplicialCategory.sHom c a).obj d) :
    ∃! y : (SimplicialCategory.sHom c b).obj d,
      CoherentNerve.sComp y (CoherentNerve.constSimplex u d) = z := by
  let Z := TopCat.toSSetObjEquiv (TopCat.of (c ⟶ a)) d z
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1
      (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
  have : Nonempty (stdSimplex ℝ (Fin (d.unop.len + 1))) := ⟨stdSimplex.vertex 0⟩
  have hb := FrFam.Hom.IsExact.bijective_comp hu hne hc
    (T := stdSimplex ℝ (Fin (d.unop.len + 1)))
  obtain ⟨x, hx⟩ := hb.2 ⟨fun t => (Z t).1, continuous_subtype_val.comp Z.continuous⟩
  have hxt : ∀ t, x t ≫ u.1 = (Z t).1 := fun t => DFunLike.congr_fun hx t
  have hxr : ∀ t, FrFam.Hom.IsRectilinear (x t) := fun t => hr _ ((hxt t).symm ▸ (Z t).2)
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (c ⟶ b)) d).symm
    ⟨fun t => ⟨x t, hxr t⟩, x.continuous.subtype_mk hxr⟩, ?_, fun y hy => ?_⟩
  · refine (TopCat.toSSetObjEquiv (TopCat.of (c ⟶ a)) d).injective
      (ContinuousMap.ext fun t => ?_)
    rw [toSSetObjEquiv_sComp, toSSetObjEquiv_constSimplex, Equiv.apply_symm_apply]
    exact Subtype.ext (hxt t)
  · let Y := TopCat.toSSetObjEquiv (TopCat.of (c ⟶ b)) d y
    have hY : (⟨fun t => (Y t).1, continuous_subtype_val.comp Y.continuous⟩ :
        C(stdSimplex ℝ (Fin (d.unop.len + 1)), c.1 ⟶ b.1)) = x := by
      refine hb.1 (ContinuousMap.ext fun t => ?_)
      have h : Y t ≫ u = Z t :=
        ((toSSetObjEquiv_sComp y (CoherentNerve.constSimplex u d) t).trans
          (congrArg (Y t ≫ ·) (toSSetObjEquiv_constSimplex u d t))).symm.trans
          (congrArg (fun z => TopCat.toSSetObjEquiv (TopCat.of (c ⟶ a)) d z t) hy)
      exact (congrArg Subtype.val h).trans (hxt t).symm
    refine (TopCat.toSSetObjEquiv (TopCat.of (c ⟶ b)) d).injective
      (ContinuousMap.ext fun t => ?_)
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (DFunLike.congr_fun hY t)

end FactorizationHomology.RectFam
