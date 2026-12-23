import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeTensor

/-!
# Commutative monoids as coalgebras

A commutative monoid is a commutative coalgebra of the opposite of the category of types, with its
coproduct.

## Main definitions

* `ComplementaryLemmas.TypeFamily.coalgebra`
-/

noncomputable section

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

namespace TypeFamily

variable (M : Type) [CommMonoid M]

/-- Over an inert map, the product over a fibre is the value at its only point. -/
theorem fibreProd_of_isInert {m n : FinBasedSet.Skel} (f : m ⟶ n) (hf : FinBasedSet.IsInert f)
    (i : Fin n) (z : ∀ j : Fin m, f.hom.hom.toFun (some j) = some i → M) (j : Fin m)
    (hj : f.hom.hom.toFun (some j) = some i) :
    fibreProd M f.hom.hom.toFun i z = z j hj := by
  obtain ⟨x, hx, hx'⟩ := hf (some i) (Option.some_ne_none i)
  have h (k : {k : Fin m // f.hom.hom.toFun (some k) = some i}) : k = ⟨j, hj⟩ :=
    Subtype.ext (Option.some_injective _ ((hx' _ k.2).trans (hx' _ hj).symm))
  exact Fintype.prod_eq_single (⟨j, hj⟩ : {k : Fin m // f.hom.hom.toFun (some k) = some i})
    fun k hk => (hk (h k)).elim

theorem rho_apply {n : ℕ} (i j : Fin n) :
    (FinBasedSet.rho n i).hom.hom.toFun (some j) = if j = i then some (0 : Fin 1) else none :=
  rfl

theorem isInert_rho {n : ℕ} (i : Fin n) : FinBasedSet.IsInert (FinBasedSet.rho n i) := by
  intro y hy
  obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 hy
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine ⟨some i, (rho_apply i i).trans (if_pos rfl), fun x hx => ?_⟩
  rcases x with _ | k
  · exact absurd hx.symm hy
  · rw [rho_apply] at hx
    exact congrArg some (by_contra fun h => hy (hx.symm.trans (if_neg h)))

theorem monoid_map_fn {m n : FinBasedSet.Skel} (f : m ⟶ n) (hf : FinBasedSet.IsInert f)
    (i : Fin n)
    (z : ∀ j : Fin m, ((monoid M).map f.op).base.hom.hom.toFun (some j) = some i → M)
    (j : Fin m) (hj : f.hom.hom.toFun (some j) = some i) :
    ((monoid M).map f.op).fn i z = z j hj :=
  fibreProd_of_isInert M f hf i z j hj

/-- The commutative monoid `M`, as a functor on finite pointed sets. -/
def sectionOver : (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ ⥤ AsSmall.{1} TypeFamily :=
  AsSmall.down.op ⋙ monoid M ⋙ AsSmall.up

theorem existsUnique_lift {A : TypeFamily} {m n : FinBasedSet.Skel} (β : n ⟶ m)
    (hβ : FinBasedSet.IsInert β) (ω : m ⟶ (show FinBasedSet.Skel from A.n))
    (g : A ⟶ (monoid M).obj (op n)) (hg : β ≫ ω = g.base) :
    ∃! k : A ⟶ (monoid M).obj (op m), k.base = ω ∧ k ≫ (monoid M).map β.op = g := by
  obtain ⟨γ, g⟩ := g
  obtain rfl : β ≫ ω = γ := hg
  have hs (i : Fin A.n) (j : Fin n) (hj : (β ≫ ω).hom.hom.toFun (some j) = some i) :
      (β.hom.hom.toFun (some j)).isSome := isSome_of_comp ω.hom.hom.map_point hj
  have hs' (i : Fin A.n) (j : Fin n) (hj : (β ≫ ω).hom.hom.toFun (some j) = some i) :
      ω.hom.hom.toFun (some ((β.hom.hom.toFun (some j)).get (hs i j hj))) = some i := by
    rw [Option.some_get]
    exact hj
  refine ⟨⟨ω, fun i z => g i fun j hj => z _ (hs' i j hj)⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine Hom.ext' rfl fun i z => congrArg (g i) (funext fun j => funext fun hj => ?_)
    exact monoid_map_fn M β hβ _ _ j (Option.some_get _).symm
  · rintro ⟨ω', k⟩ ⟨rfl, hk⟩
    refine Hom.ext' rfl fun i z => ?_
    refine Eq.trans ?_ (Hom.congr_fn hk i fun j hj => z _ (hs' i j hj))
    refine congrArg (k i) (funext fun j => funext fun hj => ?_)
    obtain ⟨x, hx, -⟩ := hβ (some j) (Option.some_ne_none j)
    rcases x with _ | l
    · exact absurd (hx.symm.trans β.hom.hom.map_point) (Option.some_ne_none j)
    refine Eq.trans ?_ (monoid_map_fn M β hβ j _ l hx).symm
    have hj' : j = (β.hom.hom.toFun (some l)).get (by rw [hx]; rfl) :=
      Option.some_injective _ (hx.symm.trans (Option.some_get _).symm)
    have aux (j' : Fin m) (h : j = j') (hj' : ω'.hom.hom.toFun (some j') = some i) :
        z j hj = z j' hj' := by
      subst h
      rfl
    exact aux _ hj' _

/-- The commutative monoid `M`, as a commutative coalgebra of the opposite of the category of
types, with its coproduct. -/
def coalgebra : CommCoalgebraObject presentation where
  sec := nerveMap (sectionOver M)
  sec_proj := rfl
  map_inert e he := by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [nerveMap_app_mk₁, SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff]
    intro A g w h
    obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := existsUnique_lift M (AsSmall.down.map f.unop) he
      (AsSmall.down.map w.unop) (AsSmall.down.map g)
      (congrArg (fun s : overFin.obj A ⟶ b => AsSmall.down.map s.unop) h)
    exact ⟨AsSmall.up.map k, ⟨congrArg (fun s => (AsSmall.up.map s).op) hk1,
      congrArg AsSmall.up.map hk2⟩, fun l hl => congrArg AsSmall.up.map (hk3 (AsSmall.down.map l)
        ⟨congrArg (fun s : overFin.obj A ⟶ a => AsSmall.down.map s.unop) hl.1,
          congrArg AsSmall.down.map hl.2⟩)⟩

end TypeFamily

end ComplementaryLemmas

end
