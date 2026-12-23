import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelStringExtend
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringReindex
import Mathlib.Data.Fin.VecNotation

/-!
# The columns of the diagram of strings of level diagrams are categories of strings

Points form a thin groupoid, isomorphisms of vertices lift, and a string with one point more is a
string and an edge out of its last vertex.

Original citation: Segal, Categories and cohomology theories.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, 8.4; Ranicki, Weiss,
On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 3.1; Dugger, A primer on
homotopy colimits (after Segal, 1974); S. Lack, Icons.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k] {C : LevelCondition k} {m : ℕ} {P R R' : Type} [Preorder P]
  [Preorder R] [Preorder R']

namespace LevelString

variable {V : R → LevelData k m P}

/-- The component of an isomorphism of strings at an edge. -/
def appIso {x y : LevelString V} (e : x ≅ y) {β γ : R} (h : β ≤ γ) : x.map h ≅ y.map h where
  hom := e.hom.app h
  inv := e.inv.app h
  hom_inv_id := congrArg (fun η : Icon x x ↦ η.app h) e.hom_inv_id
  inv_hom_id := congrArg (fun η : Icon y y ↦ η.app h) e.inv_hom_id

/-- Any two strings over one point with the same vertices are isomorphic. -/
theorem nonempty_iso_of_subsingleton [Subsingleton R] (x y : LevelString V) : Nonempty (x ≅ y) := by
  have a : ∀ {β γ : R} (h : β ≤ γ), ∃ a : x.map h ⟶ y.map h,
      β = γ → HEq a ((x.idIso β).inv ≫ (y.idIso β).hom) := by
    intro β γ h
    obtain rfl := Subsingleton.elim β γ
    exact ⟨(x.idIso β).inv ≫ (y.idIso β).hom, fun _ ↦ HEq.rfl⟩
  choose a ha using @a
  have ha' (β : R) : a (le_refl β) = (x.idIso β).inv ≫ (y.idIso β).hom :=
    eq_of_heq (ha (le_refl β) rfl)
  let η : x ⟶ y :=
    { app := fun h ↦ a h
      idIso_comm := fun β ↦ by rw [ha', Iso.hom_inv_id_assoc]
      compIso_comm := fun {β γ δ} h h' ↦ by
        obtain rfl := Subsingleton.elim β γ
        obtain rfl := Subsingleton.elim β δ
        rw [ha']
        exact comm_refl_right _ _ }
  exact ⟨@asIso _ _ _ _ η (isIso_hom η)⟩

variable {W : Fin 2 → LevelData k m P} {x y : LevelString W}

/-- Morphisms of strings of length `1` are known at the edge. -/
theorem hom_ext_edge {η θ : x ⟶ y}
    (e : η.app (Fin.zero_le (1 : Fin 2)) = θ.app (Fin.zero_le (1 : Fin 2))) : η = θ := by
  refine hom_ext_combine (n := 0) (fun {i j} h ↦ ?_) e
  obtain rfl := Subsingleton.elim (α := Fin 1) i j
  exact (app_refl η _).trans (app_refl θ _).symm

/-- Every icon at the edge is that of a morphism of strings of length `1`. -/
theorem exists_hom_edge (v : x.map (Fin.zero_le (1 : Fin 2)) ⟶ y.map (Fin.zero_le (1 : Fin 2))) :
    ∃ η : x ⟶ y, η.app (Fin.zero_le (1 : Fin 2)) = v := by
  have a : ∀ {i j : Fin 1} (h : i ≤ j),
      ∃ a : x.map (Fin.castSucc_le_castSucc_iff.2 h) ⟶ y.map (Fin.castSucc_le_castSucc_iff.2 h),
        i = j → HEq a ((x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom) := by
    intro i j h
    obtain rfl := Subsingleton.elim i j
    exact ⟨(x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom, fun _ ↦ HEq.rfl⟩
  choose a ha using @a
  have ha₁ (i : Fin 1) : a (le_refl i) = (x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom :=
    eq_of_heq (ha _ rfl)
  exact ⟨combine (n := 0) (fun h ↦ a h) v (fun i ↦ by rw [ha₁, Iso.hom_inv_id_assoc])
      fun {i j l} h h' ↦ by
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
        obtain rfl : i = l := Subsingleton.elim (α := Fin 1) i l
        rw [ha₁]
        exact comm_refl_right _ _,
    combine_app_back (fun h ↦ a h) v⟩

/-- An isomorphism of the edges of two strings of length `1` is that of an isomorphism of the
strings. -/
theorem exists_iso_of_edge
    (e : x.map (Fin.zero_le (1 : Fin 2)) ≅ y.map (Fin.zero_le (1 : Fin 2))) :
    ∃ i : x ≅ y, i.hom.app (Fin.zero_le (1 : Fin 2)) = e.hom := by
  obtain ⟨η, hη⟩ := exists_hom_edge e.hom
  obtain ⟨θ, hθ⟩ := exists_hom_edge e.inv
  refine ⟨⟨η, θ, hom_ext_edge ?_, hom_ext_edge ?_⟩, hη⟩
  · change η.app _ ≫ θ.app _ = 𝟙 _
    rw [hη, hθ, e.hom_inv_id]
  · change θ.app _ ≫ η.app _ = 𝟙 _
    rw [hη, hθ, e.inv_hom_id]

/-- Two strings of length `1` with isomorphic edges are isomorphic. -/
theorem nonempty_iso_of_edge
    (e : x.map (Fin.zero_le (1 : Fin 2)) ≅ y.map (Fin.zero_le (1 : Fin 2))) : Nonempty (x ≅ y) :=
  ⟨(exists_iso_of_edge e).choose⟩

end LevelString

namespace LevelCondition

/-- Restriction of strings to some of their vertices. -/
abbrev restrictVertices (g : R' →o R) : C.StringCat m P R ⥤ C.StringCat m P R' :=
  restrictStrings (C := C) (ColourMap.id m) OrderHom.id g

/-- Restriction along maps of points is functorial. -/
theorem reindexStrings_obj_obj {R'' : Type} [Preorder R''] (f : R'' →o R') (g : R' →o R)
    (a : C.StringCat m P R) :
    (reindexStrings f).obj ((reindexStrings g).obj a) = (reindexStrings (g.comp f)).obj a :=
  rfl

/-- A morphism of strings has the same vertices at both ends. -/
theorem fst_eq {a b : C.StringCat m P R} (u : a ⟶ b) : a.1 = b.1 := by
  cases u
  rfl

/-- There is at most one morphism of strings over a point. -/
theorem isThin_stringCat [Subsingleton R] : Quiver.IsThin (C.StringCat m P R) := by
  rintro ⟨V, x⟩ ⟨W, y⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain rfl : V = W := fst_eq u
  obtain ⟨η, rfl⟩ := (C.stringIncl V).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl V).map_surjective v
  exact congrArg _ ((LevelString.subsingleton_hom x y).elim η θ)

/-- Morphisms of strings over a point are invertible. -/
theorem isGroupoid_stringCat [Subsingleton R] : IsGroupoid (C.StringCat m P R) := by
  refine ⟨fun u ↦ ?_⟩
  cases u with
  | mk η =>
    have := LevelString.isIso_hom η
    exact inferInstanceAs (IsIso ((C.stringIncl _).map η))

/-- Isomorphisms of vertices of strings lift. -/
theorem exists_lift_vertex (i : R) {g : Fin 1 →o R} (hg : ∀ j, g j = i)
    {Φ : C.StringCat m P R ⥤ C.StringCat m P (Fin 1)} (hΦ : Φ = reindexStrings g)
    (a : C.StringCat m P R) (b : C.StringCat m P (Fin 1)) (e : Φ.obj a ≅ b) :
    ∃ a', Nonempty (a ≅ a') ∧ Φ.obj a' = b := by
  subst hΦ
  obtain rfl : g = ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩ := OrderHom.ext _ _ (funext hg)
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : (fun _ ↦ V i) = W := fst_eq e.hom
  let ε : x.map (le_refl i) ≅ y.map (le_refl (0 : Fin 1)) := (x.idIso i).symm ≪≫ y.idIso 0
  have M : ∀ {β γ : R} (h : β ≤ γ), ∃ (F : LevelHom (V β).1 (V γ).1) (q : x.map h ≅ F),
      β = i ∧ γ = i → HEq F (y.map (le_refl (0 : Fin 1))) ∧ HEq q ε := by
    intro β γ h
    by_cases hh : β = i ∧ γ = i
    · obtain ⟨rfl, rfl⟩ := hh
      exact ⟨_, ε, fun _ ↦ ⟨HEq.rfl, HEq.rfl⟩⟩
    · exact ⟨_, Iso.refl _, fun h' ↦ absurd h' hh⟩
  choose M q hq using @M
  obtain ⟨η, -⟩ := (C.stringIncl _).map_surjective
    ((reindexStrings ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩).map
      ((C.stringIncl V).mapIso (x.transportIso (fun h ↦ M h) fun h ↦ q h)).inv ≫ e.hom)
  refine ⟨⟨V, x.transport (fun h ↦ M h) fun h ↦ q h⟩,
    ⟨(C.stringIncl V).mapIso (x.transportIso _ _)⟩, congrArg (Sigma.mk _) ?_⟩
  refine LevelString.eq_of_app (fun {β γ} h ↦ ?_) η fun {β γ} h ↦ ?_
  · obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β 0
    exact eq_of_heq (hq _ ⟨rfl, rfl⟩).1
  · obtain rfl := Subsingleton.elim β γ
    obtain rfl := Subsingleton.elim β 0
    refine (LevelString.app_refl η 0).trans ?_
    have key : ∀ {A B B' : LevelHom (V i).1 (V i).1} (s : LevelHom.id _ ≅ A)
        (p : A ≅ B) (t : LevelHom.id _ ≅ B') (w : B = B'), HEq p (s.symm ≪≫ t) →
          (s ≪≫ p).inv ≫ t.hom = eqToHom w := by
      intro A B B' s p t w hp
      subst w
      cases eq_of_heq hp
      simp
    exact key (x.idIso i) (q (le_refl i)) (y.idIso 0) _ (hq _ ⟨rfl, rfl⟩).2

section Last

variable {n : ℕ} {f : Fin (n + 1) →o Fin (n + 2)} (hf : ∀ i, f i = i.castSucc)
  {g : Fin 2 →o Fin (n + 2)} (hg : g 0 = (Fin.last n).castSucc ∧ g 1 = Fin.last (n + 1))
  {Φ : C.StringCat m P (Fin (n + 2)) ⥤ C.StringCat m P (Fin (n + 1))}
  {Ψ : C.StringCat m P (Fin (n + 2)) ⥤ C.StringCat m P (Fin 2)}
  (hΦ : Φ = reindexStrings f) (hΨ : Ψ = reindexStrings g)

include hf hg hΦ hΨ

/-- Morphisms of strings are known on their fronts and last edges. -/
theorem stringCat_hom_ext {a b : C.StringCat m P (Fin (n + 2))} (u v : a ⟶ b)
    (hu : Φ.map u = Φ.map v) (hv : Ψ.map u = Ψ.map v) : u = v := by
  subst hΦ hΨ
  obtain rfl : f = LevelString.frontHom n := OrderHom.ext _ _ (funext hf)
  obtain rfl : g = ⟨![(Fin.last n).castSucc, Fin.last (n + 1)],
      by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact Fin.le_last _⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; exacts [hg.1, hg.2])
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : V = W := fst_eq u
  obtain ⟨η, rfl⟩ := (C.stringIncl V).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl V).map_surjective v
  refine congrArg _ (LevelString.hom_ext_combine (fun {i j} h ↦ ?_) ?_)
  · exact congrArg (fun ζ ↦ LevelString.Icon.app ζ h) ((C.stringIncl _).map_injective hu)
  · exact congrArg (fun ζ ↦ LevelString.Icon.app ζ (Fin.zero_le (1 : Fin 2)))
      ((C.stringIncl _).map_injective hv)

/-- Morphisms of fronts and of last edges combine. -/
theorem stringCat_exists_hom {a b : C.StringCat m P (Fin (n + 2))} (u : Φ.obj a ⟶ Φ.obj b)
    (v : Ψ.obj a ⟶ Ψ.obj b) : ∃ w : a ⟶ b, Φ.map w = u ∧ Ψ.map w = v := by
  subst hΦ hΨ
  obtain rfl : f = LevelString.frontHom n := OrderHom.ext _ _ (funext hf)
  obtain rfl : g = ⟨![(Fin.last n).castSucc, Fin.last (n + 1)],
      by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact Fin.le_last _⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; exacts [hg.1, hg.2])
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  obtain rfl : V = W := funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact congrFun (fst_eq v) 1
    | cast i => exact congrFun (fst_eq u) i
  obtain ⟨η, rfl⟩ := (C.stringIncl _).map_surjective u
  obtain ⟨θ, rfl⟩ := (C.stringIncl _).map_surjective v
  let a : ∀ {i j : Fin (n + 1)} (h : i ≤ j),
      x.map (Fin.castSucc_le_castSucc_iff.2 h) ⟶ y.map (Fin.castSucc_le_castSucc_iff.2 h) :=
    fun h ↦ η.app h
  let v : x.map (Fin.le_last (Fin.last n).castSucc) ⟶ y.map (Fin.le_last (Fin.last n).castSucc) :=
    θ.app (Fin.zero_le (1 : Fin 2))
  let w : x ⟶ y := LevelString.combine (fun h ↦ a h) v (fun i ↦ η.idIso_comm i)
    fun h h' ↦ η.compIso_comm h h'
  refine ⟨(C.stringIncl V).map w, congrArg (C.stringIncl _).map ?_,
    congrArg (C.stringIncl _).map ?_⟩
  · exact LevelString.hom_ext fun h ↦
      LevelString.combineApp_castSucc_castSucc (fun h ↦ a h) v (Fin.castSucc_le_castSucc_iff.2 h)
  · refine LevelString.hom_ext fun {β γ} h ↦ ?_
    fin_cases β <;> fin_cases γ
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl θ _).symm
    · have key : w.app (Fin.le_last (Fin.last n).castSucc) = v :=
        LevelString.combine_app_back (fun h ↦ a h) v
      exact key
    · exact absurd h (by decide)
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl θ _).symm

end Last

/-- The front of a string extended by an edge. -/
theorem reindexStrings_extend (W : WithTop R → C.Obj m P)
    (s : LevelString fun r : R ↦ (W r).1) {t : R} (ht : ∀ r, r ≤ t)
    (F : LevelHom (W t).1 (W ⊤).1) :
    (reindexStrings ⟨WithTop.some, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩).obj
      (⟨W, LevelString.extend (W := fun r ↦ (W r).1) s ht F⟩ : C.StringCat m P (WithTop R)) =
      ⟨fun r : R ↦ W r, s⟩ :=
  rfl

/-- The ends of the edge that extends a string. -/
def extensionEdge (t : R) : Fin 2 →o WithTop R :=
  ⟨![(t : WithTop R), ⊤], by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i; exact le_top⟩

/-- The last edge of a string extended by an edge. -/
theorem nonempty_reindexStrings_extend_iso (W : WithTop R → C.Obj m P)
    (s : LevelString fun r : R ↦ (W r).1) {t : R} (ht : ∀ r, r ≤ t)
    (y : C.StringsWith fun β ↦ W (extensionEdge t β)) :
    Nonempty ((reindexStrings (extensionEdge t)).obj
      (⟨W, LevelString.extend (W := fun r ↦ (W r).1) s ht (y.map (Fin.zero_le (1 : Fin 2)))⟩ :
        C.StringCat m P (WithTop R)) ≅ ⟨_, y⟩) := by
  let z : C.StringsWith fun β ↦ W (extensionEdge t β) := LevelString.reindex (extensionEdge t)
    (LevelString.extend (W := fun r ↦ (W r).1) s ht (y.map (Fin.zero_le (1 : Fin 2))))
  have e : (s.map (ht t)).comp (y.map (Fin.zero_le (1 : Fin 2))) ≅
      y.map (Fin.zero_le (1 : Fin 2)) :=
    LevelHom.hcompIso (s.idIso t).symm (Iso.refl _) ≪≫ LevelHom.idCompIso _
  obtain ⟨i⟩ := LevelString.nonempty_iso_of_edge (x := z) (y := y) e
  exact ⟨(C.stringIncl _).mapIso i⟩

/-- A string and an edge out of its last vertex glue. -/
theorem stringCat_exists_obj {n : ℕ} {f : Fin (n + 1) →o Fin (n + 2)} (hf : ∀ i, f i = i.castSucc)
    {g : Fin 2 →o Fin (n + 2)} (hg : g 0 = (Fin.last n).castSucc ∧ g 1 = Fin.last (n + 1))
    {Φ : C.StringCat m P (Fin (n + 2)) ⥤ C.StringCat m P (Fin (n + 1))}
    {Ψ : C.StringCat m P (Fin (n + 2)) ⥤ C.StringCat m P (Fin 2)}
    (hΦ : Φ = reindexStrings f) (hΨ : Ψ = reindexStrings g)
    (a : C.StringCat m P (Fin (n + 1))) (b : C.StringCat m P (Fin 2))
    (hab : a.1 (Fin.last n) = b.1 0) :
    ∃ c : C.StringCat m P (Fin (n + 2)), Nonempty (Φ.obj c ≅ a) ∧ Nonempty (Ψ.obj c ≅ b) := by
  subst hΦ hΨ
  obtain ⟨V, x⟩ := a
  obtain ⟨W, y⟩ := b
  let W' (d : C.Obj m P) : WithTop (Fin (n + 1)) → C.Obj m P := WithTop.recTopCoe d V
  obtain ⟨d, hd⟩ : ∃ d, W = fun β ↦ W' d (extensionEdge (Fin.last n) β) :=
    ⟨W 1, funext fun β ↦ by fin_cases β; exacts [hab.symm, rfl]⟩
  subst hd
  let φ : Fin (n + 2) →o WithTop (Fin (n + 1)) :=
    ⟨Fin.lastCases ⊤ fun i ↦ (i : WithTop (Fin (n + 1))), fun i j h ↦ by
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
        | cast i => simpa using h⟩
  have hφf : φ.comp f = ⟨WithTop.some, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ by
      change Fin.lastCases (motive := fun _ ↦ WithTop (Fin (n + 1))) ⊤
        (fun j ↦ (j : WithTop (Fin (n + 1)))) (f i) = _
      rw [hf, Fin.lastCases_castSucc]
      rfl)
  have hφg : φ.comp g = extensionEdge (Fin.last n) :=
    OrderHom.ext _ _ (funext fun i ↦ by
      change Fin.lastCases (motive := fun _ ↦ WithTop (Fin (n + 1))) ⊤
        (fun j ↦ (j : WithTop (Fin (n + 1)))) (g i) = _
      fin_cases i
      · exact (congrArg _ hg.1).trans (Fin.lastCases_castSucc _)
      · exact (congrArg _ hg.2).trans Fin.lastCases_last)
  refine ⟨(reindexStrings φ).obj ⟨W' d, LevelString.extend (W := fun r ↦ (W' d r).1) x
    (t := Fin.last n) Fin.le_last (y.map (Fin.zero_le (1 : Fin 2)))⟩, ⟨eqToIso ?_⟩, ?_⟩
  · rw [reindexStrings_obj_obj, hφf]
    exact reindexStrings_extend (W' d) x _ _
  · rw [reindexStrings_obj_obj, hφg]
    exact nonempty_reindexStrings_extend_iso (W' d) x _ y

/-- The transitions of a column of the diagram of strings are restrictions along maps of points. -/
theorem restrictFunctor_column (γ : SegalGamma) (a : SimplexCategoryᵒᵖ) {i j : SimplexCategory}
    (g : i ⟶ j) : restrictFunctor (C.stringDiagram.column γ a) g =
      reindexStrings (C := C) (m := γ.card) (P := Fin (a.unop.len + 1)) g.toOrderHom :=
  restrictStrings_id_eq_reindexStrings g.toOrderHom

/-- The columns of the diagram of strings are categories of strings. -/
theorem isStringColumn (γ : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    IsStringColumn (C.stringDiagram.column γ a) where
  isThin := isThin_stringCat (C := C) (m := γ.card) (P := Fin (a.unop.len + 1)) (R := Fin 1)
  isGroupoid := isGroupoid_stringCat (C := C) (m := γ.card) (P := Fin (a.unop.len + 1))
    (R := Fin 1)
  exists_lift {n} i x y e := exists_lift_vertex (C := C) (m := γ.card)
    (P := Fin (a.unop.len + 1)) (R := Fin (n + 1)) i (fun _ ↦ rfl)
    (restrictFunctor_column γ a (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) x y e
  hom_ext {n} x y u v := stringCat_hom_ext (C := C) (m := γ.card) (P := Fin (a.unop.len + 1))
    (n := n) (fun _ ↦ Fin.ext rfl) ⟨Fin.ext rfl, Fin.ext rfl⟩
    (restrictFunctor_column γ a (SimplicialSpace.frontIncl n 1))
    (restrictFunctor_column γ a (SimplicialSpace.backIncl n 1)) (a := x) (b := y) u v
  exists_hom {n} x y u v := stringCat_exists_hom (C := C) (m := γ.card)
    (P := Fin (a.unop.len + 1)) (n := n) (fun _ ↦ Fin.ext rfl) ⟨Fin.ext rfl, Fin.ext rfl⟩
    (restrictFunctor_column γ a (SimplicialSpace.frontIncl n 1))
    (restrictFunctor_column γ a (SimplicialSpace.backIncl n 1)) (a := x) (b := y) u v
  exists_obj {n} x y h := stringCat_exists_obj (C := C) (m := γ.card)
    (P := Fin (a.unop.len + 1)) (n := n) (fun _ ↦ Fin.ext rfl) ⟨Fin.ext rfl, Fin.ext rfl⟩
    (restrictFunctor_column γ a (SimplicialSpace.frontIncl n 1))
    (restrictFunctor_column γ a (SimplicialSpace.backIncl n 1)) x y
      (congrFun (congrArg Sigma.fst h) 0)

end LevelCondition

end Canon

end
