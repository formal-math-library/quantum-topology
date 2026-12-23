import Canon.Bridge.Proofs.TensorCat.TC.Universe.Nerve.GroupoidFibres
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellBasic
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringColumn
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringReindex

/-!
# Isomorphisms of vertices of strings lift relative to restrictions

Isomorphisms of some vertices of a string lift to an isomorphism of the string, and one that is
the identity on every restriction along points on which they are.

See more: Lack, *Icons*.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {R : Type} [Preorder R]

theorem LevelString.idIso_heq_of_eq {V : R → LevelData k m P} {x y : LevelString V} (h : x = y)
    (β : R) : x.map (le_refl β) = y.map (le_refl β) ∧ HEq (x.idIso β) (y.idIso β) := by
  subst h
  exact ⟨rfl, HEq.rfl⟩

namespace LevelCondition

variable {C : LevelCondition k}

/-- Isomorphisms of distinct vertices of a string lift to one which is the identity on the
restrictions on which they are. -/
theorem exists_lift_of_eq_reindex {ι κ : Type} (g : ι → R) (hg : Function.Injective g)
    (f : κ → Q →o P) (x : C.StringCat m P R) (z : ι → C.StringCat m P (Fin 1))
    {Φ : ι → C.StringCat m P R ⥤ C.StringCat m P (Fin 1)}
    (hΦ : ∀ i, Φ i = reindexStrings (OrderHom.const (Fin 1) (g i)))
    {Ψ : ι → C.StringCat m Q R ⥤ C.StringCat m Q (Fin 1)}
    (hΨ : ∀ i, Ψ i = reindexStrings (OrderHom.const (Fin 1) (g i)))
    (e : ∀ i, (Φ i).obj x ≅ z i)
    (h : ∀ i j, (restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj (z i) =
      (Ψ i).obj ((restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj x)) :
    ∃ (x' : C.StringCat m P R) (u : x ≅ x'), (∀ i, (Φ i).obj x' = z i) ∧
      ∀ j, (restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj x' =
          (restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj x ∧
        HEq ((restrictStrings (ColourMap.id m) (f j) OrderHom.id).map u.hom)
          (𝟙 ((restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj x)) := by
  obtain rfl : Φ = _ := funext hΦ
  obtain rfl : Ψ = _ := funext hΨ
  obtain ⟨V, s⟩ := x
  have hz : ∀ i, ∃ t : C.StringsWith fun _ : Fin 1 ↦ V (g i), z i = ⟨_, t⟩ := by
    intro i
    generalize z i = w, e i = e₀
    obtain ⟨W, t⟩ := w
    obtain rfl : (fun _ : Fin 1 ↦ V (g i)) = W := fst_eq e₀.hom
    exact ⟨t, rfl⟩
  choose t ht using hz
  let ε : ∀ i, s.map (le_refl (g i)) ≅ (t i).map (le_refl (0 : Fin 1)) :=
    fun i ↦ (s.idIso (g i)).symm ≪≫ (t i).idIso 0
  have hε : ∀ i j, IsEqToHom
      ((LevelHom.pullbackFunctor (ColourMap.id m) (f j)).map (ε i).hom) := by
    intro i j
    have h' := h i j
    rw [ht i] at h'
    obtain ⟨hm, hi⟩ := LevelString.idIso_heq_of_eq (eq_of_heq (Sigma.mk.inj h').2) (0 : Fin 1)
    have key : ∀ {A : Type w} [Category.{w} A] {a b b' : A} (p : a ≅ b) (q : a ≅ b') (_ : b' = b),
        HEq q p → IsEqToHom (p.inv ≫ q.hom) := by
      intro A _ a b b' p q hb hq
      subst hb
      cases eq_of_heq hq
      exact ⟨rfl, Iso.inv_hom_id _⟩
    exact (congrArg IsEqToHom
      ((LevelHom.pullbackFunctor (ColourMap.id m) (f j)).map_comp _ _)).mpr
        (key ((LevelHom.pullbackFunctor (ColourMap.id m) (f j)).mapIso (s.idIso (g i)))
          ((LevelHom.pullbackFunctor (ColourMap.id m) (f j)).mapIso ((t i).idIso 0)) hm hi)
  have M : ∀ {β γ : R} (h : β ≤ γ), ∃ (F : LevelHom (V β).1 (V γ).1) (q : s.map h ≅ F),
      (∀ i, β = g i → γ = g i → HEq F ((t i).map (le_refl (0 : Fin 1))) ∧ HEq q (ε i)) ∧
        ∀ j, IsEqToHom ((LevelHom.pullbackFunctor (ColourMap.id m) (f j)).map q.hom) := by
    intro β γ h
    by_cases hh : ∃ i, β = g i ∧ γ = g i
    · obtain ⟨i, rfl, rfl⟩ := hh
      exact ⟨_, ε i, fun i' h₁ _ ↦ (hg h₁) ▸ ⟨HEq.rfl, HEq.rfl⟩, hε i⟩
    · exact ⟨_, Iso.refl _, fun i h₁ h₂ ↦ absurd ⟨i, h₁, h₂⟩ hh,
        fun j ↦ ⟨rfl, CategoryTheory.Functor.map_id _ _⟩⟩
  choose M q hq hq' using @M
  refine ⟨⟨V, s.transport (fun h ↦ M h) fun h ↦ q h⟩,
    (C.stringIncl V).mapIso (s.transportIso _ _), fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [ht i]
    refine congrArg (Sigma.mk _) (LevelString.eq_of_app (fun {β γ} h ↦ ?_)
      ((LevelString.reindexFunctor (OrderHom.const (Fin 1) (g i))).map
        (s.transportIso (fun h ↦ M h) fun h ↦ q h).inv ≫
        (LevelString.nonempty_iso_of_subsingleton
          (LevelString.reindex (OrderHom.const (Fin 1) (g i)) s) (t i)).some.hom)
      fun {β γ} h ↦ ?_)
    · obtain rfl := Subsingleton.elim β γ
      obtain rfl := Subsingleton.elim β 0
      exact eq_of_heq (hq _ i rfl rfl).1
    · obtain rfl := Subsingleton.elim β γ
      obtain rfl := Subsingleton.elim β 0
      refine (LevelString.app_refl _ 0).trans ?_
      have key : ∀ {A B B' : LevelHom (V (g i)).1 (V (g i)).1} (a : LevelHom.id _ ≅ A)
          (p : A ≅ B) (b : LevelHom.id _ ≅ B') (w : B = B'), HEq p (a.symm ≪≫ b) →
            (a ≪≫ p).inv ≫ b.hom = eqToHom w := by
        intro A B B' a p b w hp
        subst w
        cases eq_of_heq hp
        simp
      exact key (s.idIso (g i)) (q (le_refl (g i))) ((t i).idIso 0) _
        (hq _ i rfl rfl).2
  · have E : IsEqToHom ((LevelString.pullbackFunctor (ColourMap.id m) (f j) OrderHom.id).map
        (s.transportIso (fun h ↦ M h) fun h ↦ q h).hom) := by
      have key : ∀ {V : R → LevelData k m Q} {x y : LevelString V} (η : x ⟶ y) (e : x = y),
          (∀ {β γ : R} (h : β ≤ γ), IsEqToHom (η.app h)) → IsEqToHom η := by
        intro V x y η e hη
        subst e
        refine ⟨rfl, LevelString.hom_ext fun h ↦ ?_⟩
        obtain ⟨_, h'⟩ := hη h
        exact h'
      exact key _ (LevelString.eq_of_app (fun {β γ} h ↦ (hq' h j).choose)
        ((LevelString.pullbackFunctor (ColourMap.id m) (f j) OrderHom.id).map
          (s.transportIso (fun h ↦ M h) fun h ↦ q h).hom) fun {β γ} h ↦
        (hq' h j).choose_spec) fun {β γ} h ↦ hq' h j
    obtain ⟨E', hE⟩ := E.map (C.stringIncl fun β ↦ (V β).pullback (ColourMap.id m) (f j))
    exact ⟨E'.symm, IsEqToHom.heq_id ⟨E', hE⟩⟩

/-- Isomorphisms of distinct vertices of a string lift to one which is the identity on the
restrictions on which they are. -/
theorem exists_lift_vertices {ι κ : Type} (g : ι → R) (hg : Function.Injective g)
    (f : κ → Q →o P) (x : C.StringCat m P R) (z : ι → C.StringCat m P (Fin 1))
    (e : ∀ i, (restrictVertices (OrderHom.const (Fin 1) (g i))).obj x ≅ z i)
    (h : ∀ i j, (restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj (z i) =
      (restrictVertices (OrderHom.const (Fin 1) (g i))).obj
        ((restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj x)) :
    ∃ (x' : C.StringCat m P R) (u : x ≅ x'),
      (∀ i, (restrictVertices (OrderHom.const (Fin 1) (g i))).obj x' = z i) ∧
        ∀ j, (restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj x' =
            (restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj x ∧
          HEq ((restrictStrings (ColourMap.id m) (f j) OrderHom.id).map u.hom)
            (𝟙 ((restrictStrings (ColourMap.id m) (f j) OrderHom.id).obj x)) :=
  exists_lift_of_eq_reindex g hg f x z (fun _ ↦ restrictStrings_id_eq_reindexStrings _)
    (fun _ ↦ restrictStrings_id_eq_reindexStrings _) e h

end LevelCondition

/-- The two vertices of a string of length `1` lift relative to the two ends of an edge. -/
theorem moritaStrings.exists_lift_vertices (x : (moritaStrings k).cat 1 1 1)
    (z : Fin 2 → (moritaStrings k).cat 1 1 0)
    (h : ∀ i j : Fin 2, ((moritaStrings k).restrA 1 (SimplexCategory.δ j) 0).obj (z i) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.δ i)).obj
        (((moritaStrings k).restrA 1 (SimplexCategory.δ j) 1).obj x))
    (e : ∀ i, Nonempty (((moritaStrings k).restrB 1 1 (SimplexCategory.δ i)).obj x ≅ z i)) :
    ∃ (x' : (moritaStrings k).cat 1 1 1) (u : x ≅ x'),
      (∀ i, ((moritaStrings k).restrB 1 1 (SimplexCategory.δ i)).obj x' = z i) ∧
        ∀ j, ((moritaStrings k).restrA 1 (SimplexCategory.δ j) 1).obj x' =
            ((moritaStrings k).restrA 1 (SimplexCategory.δ j) 1).obj x ∧
          HEq (((moritaStrings k).restrA 1 (SimplexCategory.δ j) 1).map u.hom)
            (𝟙 (((moritaStrings k).restrA 1 (SimplexCategory.δ j) 1).obj x)) := by
  have hd : ∀ i : Fin 2, (SimplexCategory.δ i : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌).toOrderHom =
      OrderHom.const (Fin 1) i.rev := fun i ↦ OrderHom.ext _ _ (funext fun a ↦ by
    fin_cases i <;> fin_cases a <;> rfl)
  have key : ∀ i : Fin 2, (moritaStrings k).restrB 1 1 (SimplexCategory.δ i) =
      LevelCondition.restrictVertices (OrderHom.const (Fin 1) i.rev) := fun i ↦ by
    rw [← hd]; rfl
  have keyA : ∀ i : Fin 2, (moritaStrings k).restrB 1 0 (SimplexCategory.δ i) =
      LevelCondition.restrictVertices (OrderHom.const (Fin 1) i.rev) := fun i ↦ by
    rw [← hd]; rfl
  obtain ⟨x', u, hz, hA⟩ := LevelCondition.exists_lift_vertices (C := moritaCondition k)
    (fun i : Fin 2 ↦ i.rev) Fin.rev_injective
    (fun j : Fin 2 ↦ (SimplexCategory.δ j).toOrderHom) x z
    (fun i ↦ eqToIso (Functor.congr_obj (key i) x).symm ≪≫ (e i).some)
    (fun i j ↦ (h i j).trans (Functor.congr_obj (keyA i) _))
  exact ⟨x', u, fun i ↦ (Functor.congr_obj (key i) x').trans (hz i), hA⟩

end Canon

end
