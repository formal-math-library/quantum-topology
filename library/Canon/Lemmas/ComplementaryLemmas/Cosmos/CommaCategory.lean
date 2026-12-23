import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension
import Mathlib.CategoryTheory.Comma.Basic

/-!
# Weak comma squares of categories

In the 2-category of categories a square is a weak comma square exactly when its corner is
equivalent to the comma category.

## Main results

* `ComplementaryLemmas.CategoryComma.isWeakCommaSquare_iff_isEquivalence`
-/

universe v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.CategoryComma

variable {d x y z : Cat.{v, max u v}} {p : d ⟶ x} {q : d ⟶ y} {f : x ⟶ z} {g : y ⟶ z}

/-- The functor to the comma category given by a square. -/
@[simps]
def toComma (φ : p ≫ f ⟶ q ≫ g) : d ⥤ Comma f.toFunctor g.toFunctor where
  obj X := ⟨p.toFunctor.obj X, q.toFunctor.obj X, φ.toNatTrans.app X⟩
  map m := ⟨p.toFunctor.map m, q.toFunctor.map m, φ.toNatTrans.naturality m⟩

/-- A square stays commutative with identities added. -/
theorem comp_ids {C : Type*} [Category* C] {a b c e : C} {k : a ⟶ b} {l : b ⟶ e} {m : a ⟶ c}
    {n : c ⟶ e} (h : k ≫ l = m ≫ n) : k ≫ 𝟙 _ ≫ l = 𝟙 _ ≫ m ≫ 𝟙 _ ≫ n ≫ 𝟙 _ := by
  simpa using h

/-- A 2-cell of categories is invertible if its natural transformation is. -/
theorem isIso_of_toNatTrans {F G : x ⟶ y} {θ : F ⟶ G} (h : IsIso θ.toNatTrans) : IsIso θ :=
  ⟨⟨(inv θ.toNatTrans).toCatHom₂, Cat.Hom₂.ext (IsIso.hom_inv_id _),
    Cat.Hom₂.ext (IsIso.inv_hom_id _)⟩⟩

/-- The components of an invertible 2-cell are invertible. -/
theorem isIso_app {F G : x ⟶ y} (θ : F ⟶ G) [IsIso θ] (X : x) : IsIso (θ.toNatTrans.app X) :=
  ((Cat.Hom.toNatIso (asIso θ)).app X).isIso_hom

/-- A square whose corner is the comma category is a weak comma square. -/
theorem isWeakCommaSquare_of_isEquivalence (φ : p ≫ f ⟶ q ≫ g) [(toComma φ).IsEquivalence] :
    IsWeakCommaSquare φ where
  lift e s s' ψ := by
    let E := (toComma φ).asEquivalence
    let u : e ⟶ d := (toComma ψ ⋙ E.inverse).toCatHom
    let c : u.toFunctor ⋙ toComma φ ≅ toComma ψ :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (toComma ψ) E.counitIso ≪≫
        Functor.rightUnitor _
    refine ⟨u, Cat.Hom.isoMk (Functor.isoWhiskerRight c (Comma.fst _ _)),
      Cat.Hom.isoMk (Functor.isoWhiskerRight c (Comma.snd _ _)), ?_⟩
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun X => ?_))
    have h₂ : (c.inv.app X).left ≫ (c.hom.app X).left = 𝟙 _ :=
      congrArg CommaMorphism.left (c.inv_hom_id_app X)
    have h₃ : f.toFunctor.map (c.inv.app X).left ≫ ((u.toFunctor ⋙ toComma φ).obj X).hom ≫
        g.toFunctor.map (c.hom.app X).right = ((toComma ψ).obj X).hom := by
      rw [← (c.hom.app X).w, ← Category.assoc, ← f.toFunctor.map_comp, h₂, f.toFunctor.map_id,
        Category.id_comp]
    refine Eq.trans ?_ h₃
    change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  lift₂ e u u' τ τ' w := by
    have hw (X : e) : f.toFunctor.map (τ.toNatTrans.app X) ≫
        φ.toNatTrans.app (u'.toFunctor.obj X) = φ.toNatTrans.app (u.toFunctor.obj X) ≫
          g.toFunctor.map (τ'.toNatTrans.app X) := by
      have h := congrArg (fun m => m.toNatTrans.app X) w
      change _ ≫ 𝟙 _ ≫ _ = 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ at h
      rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id] at h
      exact h
    let t : u.toFunctor ⋙ toComma φ ⟶ u'.toFunctor ⋙ toComma φ :=
      { app X := ⟨τ.toNatTrans.app X, τ'.toNatTrans.app X, hw X⟩
        naturality X Y m := CommaMorphism.ext (τ.toNatTrans.naturality m)
          (τ'.toNatTrans.naturality m) }
    let F := Functor.FullyFaithful.ofFullyFaithful (toComma φ)
    refine ⟨((F.whiskeringRight _).preimage t).toCatHom₂, ?_, ?_⟩
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun X =>
        congrArg CommaMorphism.left (F.map_preimage (t.app X))))
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun X =>
        congrArg CommaMorphism.right (F.map_preimage (t.app X))))
  conservative e u u' θ h h' := by
    refine isIso_of_toNatTrans ((NatTrans.isIso_iff_isIso_app _).2 fun X => ?_)
    have h₁ : IsIso (p.toFunctor.map (θ.toNatTrans.app X)) := isIso_app (θ ▷ p) X
    have h₂ : IsIso (q.toFunctor.map (θ.toNatTrans.app X)) := isIso_app (θ ▷ q) X
    have : IsIso ((toComma φ).map (θ.toNatTrans.app X)) :=
      (Comma.isoMk (X := (toComma φ).obj _) (Y := (toComma φ).obj _)
        (@asIso _ _ _ _ _ h₁) (@asIso _ _ _ _ _ h₂)
        ((toComma φ).map (θ.toNatTrans.app X)).w).isIso_hom
    exact isIso_of_reflects_iso _ (toComma φ)

/-- The corner of a weak comma square is the comma category. -/
theorem isEquivalence_of_isWeakCommaSquare {φ : p ≫ f ⟶ q ≫ g} (h : IsWeakCommaSquare φ) :
    (toComma φ).IsEquivalence := by
  let K : Cat.{v, max u v} := Cat.of (Comma f.toFunctor g.toFunctor)
  let s : K ⟶ x := (Comma.fst f.toFunctor g.toFunctor).toCatHom
  let s' : K ⟶ y := (Comma.snd f.toFunctor g.toFunctor).toCatHom
  let ψ : s ≫ f ⟶ s' ≫ g := (Comma.natTrans f.toFunctor g.toFunctor).toCatHom₂
  obtain ⟨u, i, i', hi⟩ := h.lift K s s' ψ
  have hw (C : K) : f.toFunctor.map (i.hom.toNatTrans.app C) ≫ C.hom =
      φ.toNatTrans.app (u.toFunctor.obj C) ≫ g.toFunctor.map (i'.hom.toNatTrans.app C) := by
    have h₁ := congrArg (fun m => m.toNatTrans.app C) hi
    change f.toFunctor.map (i.inv.toNatTrans.app C) ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = C.hom at h₁
    rw [Category.id_comp, Category.id_comp] at h₁
    rw [← h₁, ← Category.assoc, ← f.toFunctor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app,
      f.toFunctor.map_id]
    exact Category.id_comp _
  let e₁ : u.toFunctor ⋙ toComma φ ≅ 𝟭 K :=
    NatIso.ofComponents (fun C => Comma.isoMk ((Cat.Hom.toNatIso i).app C)
      ((Cat.Hom.toNatIso i').app C) (hw C)) fun m => CommaMorphism.ext
        (i.hom.toNatTrans.naturality m) (i'.hom.toNatTrans.naturality m)
  let t : d ⟶ K := (toComma φ).toCatHom
  obtain ⟨θ, h₁, h₂⟩ := h.lift₂ d (t ≫ u) (𝟙 d) (t ◁ i.hom : t ≫ u ≫ p ⟶ t ≫ s)
    (t ◁ i'.hom : t ≫ u ≫ q ⟶ t ≫ s') (by
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun X => ?_))
      exact comp_ids (hw ((toComma φ).obj X)))
  have h₃ : IsIso (t ◁ i.hom) := inferInstance
  have h₄ : IsIso (t ◁ i'.hom) := inferInstance
  have : IsIso θ := h.conservative _ _ _ θ (by rw [h₁]; exact h₃) (by rw [h₂]; exact h₄)
  have e₂ : toComma φ ⋙ u.toFunctor ≅ 𝟭 d := Cat.Hom.toNatIso (asIso θ)
  exact (CategoryTheory.Equivalence.mk (toComma φ) u.toFunctor e₂.symm e₁).isEquivalence_functor

/-- **A square of categories is a weak comma square exactly if its corner is equivalent to the comma
category.** -/
theorem isWeakCommaSquare_iff_isEquivalence (φ : p ≫ f ⟶ q ≫ g) :
    IsWeakCommaSquare φ ↔ (toComma φ).IsEquivalence :=
  ⟨isEquivalence_of_isWeakCommaSquare, fun _ => isWeakCommaSquare_of_isEquivalence φ⟩

/-- Maps between objects of the corner of a weak comma square are the commuting pairs of maps. -/
theorem existsUnique_of_isWeakCommaSquare {φ : p ≫ f ⟶ q ≫ g} (h : IsWeakCommaSquare φ) {X Y : d}
    (m : p.toFunctor.obj X ⟶ p.toFunctor.obj Y) (n : q.toFunctor.obj X ⟶ q.toFunctor.obj Y)
    (w : f.toFunctor.map m ≫ φ.toNatTrans.app Y = φ.toNatTrans.app X ≫ g.toFunctor.map n) :
    ∃! o : X ⟶ Y, p.toFunctor.map o = m ∧ q.toFunctor.map o = n := by
  have := isEquivalence_of_isWeakCommaSquare h
  let k : (toComma φ).obj X ⟶ (toComma φ).obj Y := ⟨m, n, w⟩
  have hk : (toComma φ).map ((toComma φ).preimage k) = k := (toComma φ).map_preimage k
  exact ⟨(toComma φ).preimage k, ⟨congrArg CommaMorphism.left hk, congrArg CommaMorphism.right hk⟩,
    fun o ho => (toComma φ).map_injective
      ((CommaMorphism.ext ho.1 ho.2 : (toComma φ).map o = k).trans hk.symm)⟩

/-- A square is a weak comma square if its corner has the objects and the maps of the comma
category. -/
theorem isWeakCommaSquare_of_existsUnique (φ : p ≫ f ⟶ q ≫ g)
    (hmap : ∀ {X Y : d} (m : p.toFunctor.obj X ⟶ p.toFunctor.obj Y)
      (n : q.toFunctor.obj X ⟶ q.toFunctor.obj Y),
      f.toFunctor.map m ≫ φ.toNatTrans.app Y = φ.toNatTrans.app X ≫ g.toFunctor.map n →
        ∃! o : X ⟶ Y, p.toFunctor.map o = m ∧ q.toFunctor.map o = n)
    (hobj : ∀ {C : x} {D : y} (k : f.toFunctor.obj C ⟶ g.toFunctor.obj D),
      ∃ (X : d) (i : p.toFunctor.obj X ≅ C) (j : q.toFunctor.obj X ≅ D),
        f.toFunctor.map i.hom ≫ k = φ.toNatTrans.app X ≫ g.toFunctor.map j.hom) :
    IsWeakCommaSquare φ := by
  have : (toComma φ).IsEquivalence :=
    { faithful := ⟨fun {X Y o o'} h => by
        obtain ⟨_, -, hu⟩ := hmap _ _ ((toComma φ).map o').w
        exact (hu o ⟨congrArg CommaMorphism.left h, congrArg CommaMorphism.right h⟩).trans
          (hu o' ⟨rfl, rfl⟩).symm⟩
      full := ⟨fun k => by
        obtain ⟨o, ⟨h₁, h₂⟩, -⟩ := hmap _ _ k.w
        exact ⟨o, CommaMorphism.ext h₁ h₂⟩⟩
      essSurj := ⟨fun K => by
        obtain ⟨X, i, j, h⟩ := hobj K.hom
        exact ⟨X, ⟨Comma.isoMk i j h⟩⟩⟩ }
  exact isWeakCommaSquare_of_isEquivalence φ

end ComplementaryLemmas.CategoryComma
