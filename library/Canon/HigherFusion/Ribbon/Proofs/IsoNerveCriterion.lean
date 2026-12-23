import Canon.HigherFusion.Ribbon.Proofs.LevelFunctors

/-!
# When the functor of level data is an equivalence

Let level data on a simplicial space give a functor out of the homotopy category of a Segal space
that it presents, and let weak equivalences model its levels `0` and `1`, with some vertices of
the models called standard. If the standard objects meet every isomorphism class and every
component, the arrows between standard ends hit every morphism, edges at the ends of arrows lift,
and arrows with one morphism between the same standard ends are joined, then the functor is an
equivalence.

## Main results

* `HigherFusion.Ribbon.LevelData.isEquivalence_of_criterion`.
-/

open CategoryTheory Simplicial Opposite HigherCat SSet

noncomputable section

namespace HigherFusion.Ribbon

variable {X : SimplicialObject SSet.{0}}

/-- The end of the image of a vertex. -/
theorem app_end_eq {A A' : SSet.{0}} {ι : A ⟶ X _⦋0⦌} {ι' : A' ⟶ X _⦋1⦌} {f : A' ⟶ A}
    {θ : X _⦋1⦌ ⟶ X _⦋0⦌} (h : ι' ≫ θ = f ≫ ι) {a : A' _⦋0⦌} {x : A _⦋0⦌}
    (hx : f.app _ a = x) : θ.app _ (ι'.app _ a) = ι.app _ x :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) a) h).trans (congrArg (ι.app _) hx)

/-- A value of a functor read off a value at the conjugate by equalities. -/
theorem map_eq_conj {E C : Type} [SmallCategory E] [SmallCategory C] (G : E ⥤ C) {A B A' B' : E}
    {P Q : C} (hA : A' = A) (hB : B' = B) (m : A' ⟶ B') (α : G.obj A ≅ P) (β : G.obj B ≅ Q)
    (n : P ⟶ Q) (h : G.map (eqToHom hA.symm ≫ m ≫ eqToHom hB) = α.hom ≫ n ≫ β.inv) :
    G.map m = (G.mapIso (eqToIso hA) ≪≫ α).hom ≫ n ≫ (G.mapIso (eqToIso hB) ≪≫ β).inv := by
  subst hA hB
  simpa using h

namespace LevelData

variable {C : Type} [SmallCategory C]

/-- **The criterion**: a functor with the values of level data is an equivalence when, in models
of the levels, the standard objects and arrows hit all objects and morphisms and arrows with one
morphism are joined. -/
theorem isEquivalence_of_criterion (D : LevelData X C) {Y : NUpleSimplicialSpace.{0} (0 + 1)}
    (i : NUpleSimplicialSpace.ofSimplicial.obj X ⟶ Y)
    (hi : ∀ K, HigherCat.IsWeakEquivalence (i.app K)) [∀ K, SSet.KanComplex (Y.obj K)]
    (hY : IsSegalSpace Y.zeroSlice) (G : hoCat Y ⥤ C)
    (e : ∀ x, G.obj (imageObj i x) ≅ D.obj x)
    (hG : ∀ {x y} (a : (X _⦋1⦌) _⦋0⦌) (hs : edgeSource X a = x) (ht : edgeTarget X a = y),
      G.map ((hoCat.map i).map (arrowMor a hs ht)) = (e x).hom ≫ D.hom a hs ht ≫ (e y).inv)
    {A₀ B₀ A₁ : SSet.{0}} (ι : A₀ ⟶ X _⦋0⦌) (ι' : B₀ ⟶ X _⦋0⦌) (ι₁ : A₁ ⟶ X _⦋1⦌)
    (s : A₁ ⟶ A₀) (t : A₁ ⟶ B₀)
    (hs : ι₁ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = s ≫ ι)
    (ht : ι₁ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = t ≫ ι')
    (wι : HigherCat.IsWeakEquivalence ι) (wι' : HigherCat.IsWeakEquivalence ι')
    (wι₁ : HigherCat.IsWeakEquivalence ι₁) (P₀ : A₀ _⦋0⦌ → Prop) (P₁ : B₀ _⦋0⦌ → Prop)
    (ess : ∀ c, ∃ x, P₀ x ∧ Nonempty (D.obj (ι.app _ x) ≅ c))
    (reach₀ : ∀ x, ∃ x', P₀ x' ∧ Relation.EqvGen (fun u v => Nonempty (Edge u v)) x x')
    (reach₁ : ∀ y, ∃ y', P₁ y' ∧ Relation.EqvGen (fun u v => Nonempty (Edge u v)) y y')
    (full : ∀ x y, P₀ x → P₁ y → ∀ m : D.obj (ι.app _ x) ⟶ D.obj (ι'.app _ y),
      ∃ (a : A₁ _⦋0⦌) (hx : s.app _ a = x) (hy : t.app _ a = y),
        D.hom (ι₁.app _ a) (app_end_eq hs hx) (app_end_eq ht hy) = m)
    (lift₀ : LiftsEdges s t) (lift₁ : LiftsEdges t s)
    (join : ∀ x y, P₀ x → P₁ y → ∀ (a a' : A₁ _⦋0⦌) (hx : s.app _ a = x) (hy : t.app _ a = y)
      (hx' : s.app _ a' = x) (hy' : t.app _ a' = y),
      D.hom (ι₁.app _ a) (app_end_eq hs hx) (app_end_eq ht hy) =
        D.hom (ι₁.app _ a') (app_end_eq hs hx') (app_end_eq ht hy') → FibreJoined s t a a') :
    G.IsEquivalence := by
  have : SSet.KanComplex (Y.zeroSlice _⦋0⦌) := inferInstanceAs (SSet.KanComplex (Y.obj _))
  let M : ArrowModel Y :=
    { A₀ := A₀
      B₀ := B₀
      A₁ := A₁
      src := ι ≫ (sliceMap i).app _
      tgt := ι' ≫ (sliceMap i).app _
      arr := ι₁ ≫ (sliceMap i).app _
      s := s
      t := t
      arr_s := by
        rw [Category.assoc, ← (sliceMap i).naturality, ← Category.assoc, hs, Category.assoc]
      arr_t := by
        rw [Category.assoc, ← (sliceMap i).naturality, ← Category.assoc, ht, Category.assoc]
      isWeakEquivalence_src := wι.comp (hi _)
      isWeakEquivalence_tgt := wι'.comp (hi _)
      isWeakEquivalence_arr := wι₁.comp (hi _) }
  let ex : ∀ x, G.obj (M.srcObj x) ≅ D.obj (ι.app _ x) := fun x =>
    G.mapIso (eqToIso (imageObj_eq i (ι.app _ x))) ≪≫ e _
  let ey : ∀ y, G.obj (M.tgtObj y) ≅ D.obj (ι'.app _ y) := fun y =>
    G.mapIso (eqToIso (imageObj_eq i (ι'.app _ y))) ≪≫ e _
  have val : ∀ (a : A₁ _⦋0⦌) {x y} (hx : s.app _ a = x) (hy : t.app _ a = y),
      G.map (M.arrow a hx hy) =
        (ex x).hom ≫ D.hom (ι₁.app _ a) (app_end_eq hs hx) (app_end_eq ht hy) ≫ (ey y).inv :=
    fun a {x y} hx hy => by
    have h := (congrArg G.map (map_arrowMor_eq i (ι₁.app _ a) (app_end_eq hs hx) (app_end_eq ht hy)
      (M.edgeSource_arr hx) (M.edgeTarget_arr hy))).symm.trans
      (hG (ι₁.app _ a) (app_end_eq hs hx) (app_end_eq ht hy))
    exact map_eq_conj G (imageObj_eq i _) (imageObj_eq i _) _ (e _) (e _) _ h
  have zig : ∀ {K : SSet.{0}} (f : K ⟶ Y.zeroSlice _⦋0⦌) {x x' : K _⦋0⦌},
      Relation.EqvGen (fun u v => Nonempty (Edge u v)) x x' →
        Nonempty (hoCat.mk (objAt (f.app _ x)) ≅ hoCat.mk (objAt (f.app _ x'))) :=
    by
    intro K f x x' h
    induction h with
    | rel a b hab => exact ⟨pathAtIso (hab.some.map f)⟩
    | refl a => exact ⟨Iso.refl _⟩
    | symm a b _ ih => exact ⟨ih.some.symm⟩
    | trans a b c _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩
  have std₀ : ∀ c, ∃ x, P₀ x ∧ Nonempty (c ≅ M.srcObj x) := fun c => by
    obtain ⟨x, ⟨w⟩⟩ := exists_iso_objAt M.isWeakEquivalence_src c
    obtain ⟨x', hx', hz⟩ := reach₀ x
    obtain ⟨v⟩ := zig M.src hz
    exact ⟨x', hx', ⟨w ≪≫ v⟩⟩
  have std₁ : ∀ c, ∃ y, P₁ y ∧ Nonempty (c ≅ M.tgtObj y) := fun c => by
    obtain ⟨y, ⟨w⟩⟩ := exists_iso_objAt M.isWeakEquivalence_tgt c
    obtain ⟨y', hy', hz⟩ := reach₁ y
    obtain ⟨v⟩ := zig M.tgt hz
    exact ⟨y', hy', ⟨w ≪≫ v⟩⟩
  have hfull : G.Full := ⟨fun {c d} m => by
    obtain ⟨x, hx, ⟨w⟩⟩ := std₀ c
    obtain ⟨y, hy, ⟨v⟩⟩ := std₁ d
    obtain ⟨a, ha, hb, h⟩ :=
      full x y hx hy ((ex x).inv ≫ G.map w.inv ≫ m ≫ G.map v.hom ≫ (ey y).hom)
    refine ⟨w.hom ≫ M.arrow a ha hb ≫ v.inv, ?_⟩
    rw [G.map_comp, G.map_comp, val a ha hb, h]
    simp [← G.map_comp_assoc]⟩
  have hfaith : G.Faithful := ⟨fun {c d} u u' h => by
    obtain ⟨x, hx, ⟨w⟩⟩ := std₀ c
    obtain ⟨y, hy, ⟨v⟩⟩ := std₁ d
    obtain ⟨a, ha, hb, hu⟩ := M.exists_arrow_eq hY lift₀ lift₁ (w.inv ≫ u ≫ v.hom)
    obtain ⟨a', ha', hb', hu'⟩ := M.exists_arrow_eq hY lift₀ lift₁ (w.inv ≫ u' ≫ v.hom)
    have hm : G.map (M.arrow a ha hb) = G.map (M.arrow a' ha' hb') := by
      rw [hu, hu', G.map_comp, G.map_comp, h, ← G.map_comp, ← G.map_comp]
    rw [val, val, cancel_epi, cancel_mono] at hm
    have hj := join x y hx hy a a' ha hb ha' hb' hm
    obtain ⟨hs', ht', heq⟩ := ArrowModel.arrow_eq_of_joined (M := M) hj
    subst ha hb
    rw [show M.arrow a rfl rfl = M.arrow a' ha' hb' from heq, hu'] at hu
    exact (cancel_mono v.hom).1 ((cancel_epi w.inv).1 hu.symm)⟩
  have hess : G.EssSurj := ⟨fun c => by
    obtain ⟨x, -, ⟨w⟩⟩ := ess c
    exact ⟨M.srcObj x, ⟨ex x ≪≫ w⟩⟩⟩
  exact { }

end LevelData

end HigherFusion.Ribbon
