import Canon.HigherFusion.Condensation.Proofs.InjectiveCells.Degree
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Exhaustion
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# The filtration of a monomorphism by degree, and cellwise fibrations

A monomorphism into a diagram on multi-indices is filtered by the elements coming from indices of
small total degree. A map into a member of the filtration is continued to the next by maps out of
the levels of the next degree which agree with it on the boundaries.

A cellwise fibration lifts against the products of the boundaries with horns and against their
pushout-products with the corepresented diagrams, so restriction to the boundary is a Kan
fibration.

## Main definitions

* `HigherFusion.Condensation.cellsBelow i d`: the filtration, a diagram.
* `HigherFusion.Condensation.cellBoundary c`, `HigherFusion.Condensation.IsCellwiseFibration p`.

## Main results

* `HigherFusion.Condensation.exists_extend_cellsBelow`: one step of the filtration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ}

section Filtration

variable {A X E : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (i : A ⟶ X)

/-- The elements at an index coming from the source or from an index of degree below `d`. -/
def cellsBelowAt (d : ℕ) (j : (MultiSimplex n)ᵒᵖ) : (X.obj j).Subcomplex where
  obj l := {x | (∃ a, (i.app j).app l a = x) ∨
    ∃ (c : MultiSimplex n) (f : j.unop ⟶ c) (y : (X.obj (op c)).obj l),
      degree c < d ∧ (X.map f.op).app l y = x}
  map {l l'} θ := by
    rintro x (⟨a, rfl⟩ | ⟨c, f, y, hc, rfl⟩)
    · exact .inl ⟨(A.obj j).map θ a, NatTrans.naturality_apply (i.app j) θ a⟩
    · exact .inr ⟨c, f, (X.obj (op c)).map θ y, hc, NatTrans.naturality_apply (X.map f.op) θ y⟩

variable {i} {d d' : ℕ} {j j' : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}

/-- The members of the filtration are stable under the operators. -/
theorem map_mem_cellsBelowAt (g : j ⟶ j') {x : (X.obj j).obj l}
    (hx : x ∈ (cellsBelowAt i d j).obj l) :
    (X.map g).app l x ∈ (cellsBelowAt i d j').obj l := by
  rcases hx with ⟨a, rfl⟩ | ⟨c, f, y, hc, rfl⟩
  · exact .inl ⟨(A.map g).app l a, ConcreteCategory.congr_hom
      (NatTrans.congr_app (i.naturality g) l) a⟩
  · refine .inr ⟨c, g.unop ≫ f, y, hc, ?_⟩
    rw [op_comp, X.map_comp]
    rfl

/-- The filtration increases with the degree. -/
theorem cellsBelowAt_mono (h : d ≤ d') : cellsBelowAt i d j ≤ cellsBelowAt i d' j := fun l => by
  rintro x (h₁ | ⟨c, f, y, hc, rfl⟩)
  exacts [.inl h₁, .inr ⟨c, f, y, hc.trans_le h, rfl⟩]

/-- Every simplex lies in the member above the degree of its index. -/
theorem mem_cellsBelowAt_self (x : (X.obj j).obj l) :
    x ∈ (cellsBelowAt i (degree j.unop + 1) j).obj l :=
  .inr ⟨j.unop, 𝟙 _, x, Nat.lt_succ_self _,
    ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id j) l) x⟩

/-- A map factoring below `d` carries every element into the filtration. -/
theorem map_mem_of_factorsBelow {c c' : MultiSimplex n} {g : c ⟶ c'} (hg : FactorsBelow d g)
    (w : (X.obj (op c')).obj l) : (X.map g.op).app l w ∈ (cellsBelowAt i d (op c)).obj l := by
  obtain ⟨e, a, b, he, rfl⟩ := hg
  exact .inr ⟨e, a, (X.map b.op).app l w, he,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp b.op a.op) l) w).symm⟩

variable (i d) in
/-- The filtration as a diagram. -/
def cellsBelow : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} where
  obj j := cellsBelowAt i d j
  map g := SSet.Subcomplex.lift ((cellsBelowAt i d _).ι ≫ X.map g) (by
    rintro l x ⟨y, rfl⟩
    exact map_mem_cellsBelowAt g y.2)
  map_id j := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id j) l) x.1)
  map_comp f g := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp f g) l) x.1)

variable (i d) in
/-- The inclusion of a member of the filtration. -/
def cellsBelowι : cellsBelow i d ⟶ X where
  app j := (cellsBelowAt i d j).ι
  naturality _ _ _ := rfl

/-- The inclusion of a member of the filtration in a later one. -/
def cellsBelowLE (h : d ≤ d') : cellsBelow i d ⟶ cellsBelow i d' where
  app _ := SSet.Subcomplex.homOfLE (cellsBelowAt_mono h)
  naturality _ _ _ := rfl

/-- The inclusions of the members commute with the inclusions into the whole. -/
theorem cellsBelowLE_ι (h : d ≤ d') :
    (cellsBelowLE h : cellsBelow i d ⟶ _) ≫ cellsBelowι i d' = cellsBelowι i d :=
  rfl

/-- The inclusions of the members compose. -/
theorem cellsBelowLE_comp {d'' : ℕ} (h : d ≤ d') (h' : d' ≤ d'') :
    (cellsBelowLE h : cellsBelow i d ⟶ _) ≫ cellsBelowLE h' = cellsBelowLE (h.trans h') :=
  rfl

/-- The inclusion of a member in itself is the identity. -/
theorem cellsBelowLE_refl : (cellsBelowLE le_rfl : cellsBelow i d ⟶ _) = 𝟙 _ :=
  rfl

variable (i d) in
/-- The source maps into every member of the filtration. -/
def toCellsBelow : A ⟶ cellsBelow i d where
  app j := SSet.Subcomplex.lift (i.app j) (by
    rintro l x ⟨a, rfl⟩
    exact .inl ⟨a, rfl⟩)
  naturality j j' g := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun a =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality g) l) a)

/-- The source maps to the whole by the given map. -/
theorem toCellsBelow_ι : toCellsBelow i d ≫ cellsBelowι i d = i :=
  rfl

/-- The maps from the source commute with the inclusions of the members. -/
theorem toCellsBelow_le (h : d ≤ d') :
    toCellsBelow i d ≫ cellsBelowLE h = toCellsBelow i d' :=
  rfl

/-- The first member of the filtration is the image of the source. -/
theorem isIso_toCellsBelow_zero [Mono i] : IsIso (toCellsBelow i 0) := by
  have : ∀ j, IsIso ((toCellsBelow i 0).app j) := fun j => by
    have : ∀ l, IsIso (((toCellsBelow i 0).app j).app l) := fun l =>
      (isIso_iff_bijective _).2 ⟨fun a b h =>
        ((mono_iff_injective _).1 (inferInstance : Mono ((i.app j).app l)))
          (congrArg Subtype.val h),
        fun ⟨x, hx⟩ => hx.elim (fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩)
          fun ⟨_, _, _, hc, _⟩ => absurd hc (Nat.not_lt_zero _)⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- An element of the next member comes from the last or from an index of the next degree. -/
theorem exists_rep {x : (X.obj j).obj l} (hx : x ∈ (cellsBelowAt i (d + 1) j).obj l) :
    x ∈ (cellsBelowAt i d j).obj l ∨ ∃ (c : MultiSimplex n) (f : j.unop ⟶ c)
      (y : (X.obj (op c)).obj l), degree c = d ∧ (X.map f.op).app l y = x := by
  rcases hx with h | ⟨c, f, y, hc, rfl⟩
  · exact .inl (.inl h)
  · rcases (Nat.lt_succ_iff.1 hc).lt_or_eq with hc' | hc'
    exacts [.inl (.inr ⟨c, f, y, hc', rfl⟩), .inr ⟨c, f, y, hc', rfl⟩]

/-- Outside the member of the filtration, the element of degree `d` it comes from and the map
bringing it are unique. -/
theorem rep_unique {c c' : MultiSimplex n} {f : j.unop ⟶ c} {f' : j.unop ⟶ c'}
    {y : (X.obj (op c)).obj l} {y' : (X.obj (op c')).obj l} (hc : degree c = d)
    (hc' : degree c' = d) (hx : (X.map f.op).app l y ∉ (cellsBelowAt i d j).obj l)
    (e : (X.map f.op).app l y = (X.map f'.op).app l y') :
    ∃ h : c = c', f' = f ≫ eqToHom h ∧ y' = h ▸ y := by
  have hmap : ∀ {a b e : MultiSimplex n} (s : a ⟶ b) (t : b ⟶ e) (z : (X.obj (op e)).obj l),
      (X.map (s ≫ t).op).app l z = (X.map s.op).app l ((X.map t.op).app l z) := fun s t z => by
    rw [op_comp, X.map_comp]
    rfl
  have hy : y ∉ (cellsBelowAt i d (op c)).obj l := fun hy => hx (map_mem_cellsBelowAt f.op hy)
  have hf := (exists_surjective_fac f hc.le).resolve_left fun h => hx (map_mem_of_factorsBelow h y)
  have key : ∀ s : c ⟶ j.unop, s ≫ f = 𝟙 c → ∃ h : c = c', s ≫ f' = eqToHom h ∧ y' = h ▸ y :=
    fun s hs => by
      have hy' : y = (X.map (s ≫ f').op).app l y' := by
        rw [hmap, ← e]
        rw [← hmap, hs, op_id, X.map_id]
        rfl
      rcases factorsBelow_or_eq (s ≫ f') hc.le hc'.le with h | ⟨h, hh⟩
      · exact absurd (hy'.symm ▸ map_mem_of_factorsBelow h y') hy
      · subst h
        refine ⟨rfl, hh, ?_⟩
        rw [hy', hh, eqToHom_refl, op_id, X.map_id]
        rfl
  obtain ⟨s, hs⟩ := exists_section f hf
  obtain ⟨rfl, -, hyy⟩ := key s hs
  refine ⟨rfl, ?_, hyy⟩
  rw [eqToHom_refl, Category.comp_id]
  exact (eq_of_sections hf fun t ht => by
    obtain ⟨h, hh, -⟩ := key t ht
    exact hh).symm

/-- **One step of the filtration.** A map out of a member and maps out of the levels of the next
degree, agreeing with it on that member and along maps factoring below, give a map out of the next
member. -/
theorem exists_extend_cellsBelow (φ : cellsBelow i d ⟶ E)
    (m : ∀ c : MultiSimplex n, degree c = d → (X.obj (op c) ⟶ E.obj (op c)))
    (hm : ∀ c hc, (cellsBelowAt i d (op c)).ι ≫ m c hc = φ.app (op c))
    (hb : ∀ c hc (c' : MultiSimplex n) (g : c' ⟶ c) (hg : FactorsBelow d g) l
      (w : (X.obj (op c)).obj l), (E.map g.op).app l ((m c hc).app l w) =
        (φ.app (op c')).app l ⟨(X.map g.op).app l w, map_mem_of_factorsBelow hg w⟩) :
    ∃ ψ : cellsBelow i (d + 1) ⟶ E, cellsBelowLE (Nat.le_succ d) ≫ ψ = φ ∧
      ∀ c hc l (w : (X.obj (op c)).obj l), (ψ.app (op c)).app l
        ⟨w, cellsBelowAt_mono (by rw [← hc]) l (mem_cellsBelowAt_self w)⟩ =
          (m c hc).app l w := by
  classical
  let val : ∀ j l, (cellsBelowAt i (d + 1) j).obj l → (E.obj j).obj l := fun j l x =>
    if h : x.1 ∈ (cellsBelowAt i d j).obj l then (φ.app j).app l ⟨x.1, h⟩
    else
      have r := (exists_rep x.2).resolve_left h
      (E.map r.choose_spec.choose.op).app l
        ((m r.choose r.choose_spec.choose_spec.choose_spec.1).app l
          r.choose_spec.choose_spec.choose)
  have hval₀ : ∀ j l (x : (cellsBelowAt i (d + 1) j).obj l)
      (h : x.1 ∈ (cellsBelowAt i d j).obj l), val j l x = (φ.app j).app l ⟨x.1, h⟩ :=
    fun j l x h => dif_pos h
  have hval : ∀ j l (c : MultiSimplex n) (hc : degree c = d) (f : j.unop ⟶ c)
      (y : (X.obj (op c)).obj l) (x : (cellsBelowAt i (d + 1) j).obj l),
      (X.map f.op).app l y = x.1 → val j l x = (E.map f.op).app l ((m c hc).app l y) := by
    intro j l c hc f y x hx
    by_cases h : x.1 ∈ (cellsBelowAt i d j).obj l
    · rw [hval₀ j l x h]
      rcases exists_surjective_fac f hc.le with hf | hf
      · rw [hb c hc _ f hf l y]
        exact congrArg ((φ.app j).app l) (Subtype.ext hx.symm)
      · obtain ⟨s, hs⟩ := exists_section f hf
        have hy : (X.map s.op).app l x.1 = y := by
          rw [← hx]
          refine (ConcreteCategory.congr_hom
            (NatTrans.congr_app (X.map_comp f.op s.op) l) y).symm.trans ?_
          rw [← op_comp, hs, op_id, X.map_id]
          rfl
        have hy' : y ∈ (cellsBelowAt i d (op c)).obj l := hy ▸ map_mem_cellsBelowAt s.op h
        rw [show (m c hc).app l y = (φ.app (op c)).app l ⟨y, hy'⟩ from
          ConcreteCategory.congr_hom (NatTrans.congr_app (hm c hc) l) ⟨y, hy'⟩]
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (φ.naturality f.op) l) ⟨y, hy'⟩)
        exact congrArg ((φ.app j).app l) (Subtype.ext hx.symm)
    · have key : ∀ (c' : MultiSimplex n) (hc' : degree c' = d) (f' : j.unop ⟶ c')
          (y' : (X.obj (op c')).obj l), (X.map f'.op).app l y' = x.1 →
          (E.map f'.op).app l ((m c' hc').app l y') = (E.map f.op).app l ((m c hc).app l y) :=
        fun c' hc' f' y' hx' => by
          obtain ⟨rfl, hf, hy⟩ := rep_unique hc hc' (by rw [hx]; exact h) (hx.trans hx'.symm)
          rw [eqToHom_refl, Category.comp_id] at hf
          subst hf hy
          rfl
      refine (dif_neg h).trans (key _ _ _ _ ?_)
      exact ((exists_rep x.2).resolve_left h).choose_spec.choose_spec.choose_spec.2
  let ψ : cellsBelow i (d + 1) ⟶ E :=
    { app := fun j =>
        { app := fun l => ↾fun x => val j l x
          naturality := fun l l' θ => by
            ext x
            rcases exists_rep x.2 with h | ⟨c, f, y, hc, hx⟩
            · refine (hval₀ j l' ((cellsBelowAt i (d + 1) j).toFunctor.map θ x)
              ((cellsBelowAt i d j).map θ h)).trans ?_
              refine Eq.trans ?_ (congrArg ((E.obj j).map θ) (hval₀ j l x h)).symm
              exact NatTrans.naturality_apply (φ.app j) θ ⟨x.1, h⟩
            · refine (hval j l' c hc f ((X.obj (op c)).map θ y) _ ?_).trans ?_
              · rw [NatTrans.naturality_apply (X.map f.op) θ y, hx]
                rfl
              · refine Eq.trans ?_ (congrArg ((E.obj j).map θ) (hval j l c hc f y x hx)).symm
                rw [NatTrans.naturality_apply (m c hc) θ y]
                exact NatTrans.naturality_apply (E.map f.op) θ _ }
      naturality := fun j j' g => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => by
        rcases exists_rep x.2 with h | ⟨c, f, y, hc, hx⟩
        · refine (hval₀ j' l _ (map_mem_cellsBelowAt g h)).trans ?_
          refine Eq.trans ?_ (congrArg ((E.map g).app l) (hval₀ j l x h)).symm
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) l) ⟨x.1, h⟩
        · refine (hval j' l c hc (g.unop ≫ f) y _ ?_).trans ?_
          · rw [op_comp, X.map_comp]
            exact congrArg ((X.map g).app l) hx
          · refine Eq.trans ?_ (congrArg ((E.map g).app l) (hval j l c hc f y x hx)).symm
            rw [op_comp, E.map_comp]
            rfl }
  refine ⟨ψ, ?_, fun c hc l w => ?_⟩
  · ext j l x
    exact hval₀ j l _ x.2
  · refine (hval (op c) l c hc (𝟙 c) w _ ?_).trans ?_
    · rw [op_id, X.map_id]
      rfl
    · rw [op_id, E.map_id]
      rfl

end Filtration

section Cellwise

/-- The boundary of a corepresented diagram: the maps factoring through a smaller degree. -/
def cellBoundaryShape (c : MultiSimplex n) :
    Subfunctor (coyoneda.obj (op (op c)) ⋙ uliftFunctor.{u, 0}) where
  obj j := {g | FactorsBelow (degree c) g.down.unop}
  map {j j'} h := fun g ⟨e, a, b, he, hab⟩ =>
    ⟨e, h.unop ≫ a, b, he, by
      rw [Category.assoc, hab]
      rfl⟩

/-- The boundary of a corepresented diagram, with discrete levels. -/
abbrev cellBoundary (c : MultiSimplex n) : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} :=
  (cellBoundaryShape c).toFunctor ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The inclusion of the boundary. -/
abbrev cellBoundaryι (c : MultiSimplex n) :
    cellBoundary.{u} c ⟶ mapSpace.uliftCorep.{u} (op c) :=
  Functor.whiskerRight (cellBoundaryShape c).ι (Functor.const SimplexCategoryᵒᵖ)

/-- The inclusion of the boundary is a monomorphism. -/
instance mono_cellBoundaryι (c : MultiSimplex n) : Mono (cellBoundaryι.{u} c) := by
  have : ∀ j, Mono ((cellBoundaryι.{u} c).app j) := fun j => by
    have : ∀ l, Mono (((cellBoundaryι.{u} c).app j).app l) := fun l =>
      (mono_iff_injective _).2 fun a b h => Subtype.ext h
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

variable {X Y : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- A map lifting against the cells: the products of the boundaries with horns, and their
pushout-products with the corepresented diagrams. -/
structure IsCellwiseFibration (p : X ⟶ Y) : Prop where
  box (c : MultiSimplex n) (m : ℕ) (k : Fin (m + 2)) :
    HasLiftingProperty (mapSpace.box (cellBoundaryι.{u} c) Λ[m + 1, k].ι) p
  product (c : MultiSimplex n) (m : ℕ) (k : Fin (m + 2)) :
    HasLiftingProperty (Functor.whiskerLeft (cellBoundary.{u} c)
      ((tensoringRight SSet.{u}).map Λ[m + 1, k].ι)) p

namespace IsCellwiseFibration

variable {p : X ⟶ Y} (hp : IsCellwiseFibration p)

include hp

/-- Composition with a cellwise fibration is a fibration of maps out of a boundary. -/
theorem fibration_postcomp (c : MultiSimplex n) :
    Fibration (mapSpace.postcomp (cellBoundary.{u} c) p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨k⟩⟩ := hi
  refine ⟨fun {u v} sq => ?_⟩
  let g := Functor.whiskerLeft (cellBoundary.{u} c) ((tensoringRight SSet.{u}).map Λ[m + 1, k].ι)
  have := hp.product c m k
  have sq' : CommSq (mapSpace.homEquiv u) g p (mapSpace.homEquiv v) :=
    ⟨(congrArg mapSpace.homEquiv sq.w).trans (mapSpace.homEquiv_comp _ v)⟩
  refine CommSq.HasLift.mk' ⟨mapSpace.homEquiv.symm sq'.lift, mapSpace.homEquiv.injective ?_,
    mapSpace.homEquiv.injective ?_⟩
  · rw [mapSpace.homEquiv_comp, Equiv.apply_symm_apply]
    exact sq'.fac_left
  · refine Eq.trans ?_ sq'.fac_right
    change mapSpace.homEquiv (mapSpace.homEquiv.symm sq'.lift) ≫ p = _
    rw [Equiv.apply_symm_apply]

end IsCellwiseFibration

end Cellwise

end HigherFusion.Condensation
