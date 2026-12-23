/-
Right exact displayed functors with given values over `⟨0⟩`.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EquivFib
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Move

/-!
# Right exact displayed functors with given values over `⟨0⟩`

The values of a displayed functor at objects may be replaced by isomorphic ones. Since right exact
displayed functors over `⟨0⟩` are isomorphic, those over `⟨1⟩` may be given there.

## Main definition

* `FurtherProofs.CatC.Displayed.Map.conj`: a displayed functor with other values.

## Main result

* `FurtherProofs.CatC.Displayed.IsRexFamily.exists_map_eq`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

section Conj

variable {m : SegalGamma} {P : Type} [Preorder P] {V V' : Displayed m P}

theorem hom_comp_inv_comp {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x y : V.Fib i r} (e : x ≅ y) {z : V.Ob j (r ≫ g)} (a : V.Hom h g x z) :
    (V.comp e.hom (V.comp e.inv a : V.Hom h g y z) : V.Hom h g x z) = a :=
  (V.assoc e.hom e.inv a).symm.trans
    ((congrArg (fun b : x ⟶ x => (V.comp b a : V.Hom h g x z)) e.hom_inv_id).trans (V.id_comp a))

variable (F : V ⟶ V') (y : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (x : V.Fib i r),
  Σ y : V'.Fib i r, (Map.fib F i r).obj x ≅ y)

/-- The displayed functor `F` with other values. -/
def Map.conj : V ⟶ V' where
  obj {i k r} x := (y (i := i) (k := k) (r := r) x).1
  map {i j h k l r g a b} f := V'.comp (h := le_refl i) (h' := h) (y (r := r) a).2.inv
    (V'.comp (F.map f) (y (r := r ≫ g) b).2.hom)
  map_id x := (congrArg (V'.comp (y x).2.inv) ((comp_congr (F.map_id x) (y x).2.hom).trans
    (V'.id_comp _))).trans (y x).2.inv_hom_id
  map_comp {i j l h h' k k' k'' r g g' a b c} f f' := by
    refine Eq.trans ?_ (V'.assoc (y a).2.inv _ _).symm
    refine congrArg (V'.comp (y a).2.inv) ?_
    refine Eq.trans ?_ (V'.assoc (F.map f) (y (r := r ≫ g) b).2.hom _).symm
    refine (comp_congr (F.map_comp f f') (y (r := r ≫ g ≫ g') c).2.hom).trans ?_
    refine (V'.assoc (F.map f) (F.map f') (y (r := r ≫ g ≫ g') c).2.hom).trans ?_
    exact congrArg (V'.comp (F.map f)) (hom_comp_inv_comp _ _).symm

/-- The functors over a place are isomorphic. -/
def Map.conjIso (i : P) {k : SegalGamma} (r : m ⟶ k) :
    Map.fib F i r ≅ Map.fib (Map.conj F y) i r :=
  NatIso.ofComponents (fun x => (y x).2) fun {a _} _ => (hom_comp_inv_comp (y a).2 _).symm

variable {F y} in
theorem Map.conj_map_heq {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {a : V.Fib i r} {b : V.Fib j (r ≫ g)} {f : V.Hom h g a b}
    {p : Σ y : V'.Fib i r, (Map.fib F i r).obj a ≅ y}
    {q : Σ y : V'.Fib j (r ≫ g), (Map.fib F j (r ≫ g)).obj b ≅ y} (hp : y a = p) (hq : y b = q)
    {f' : V'.Hom h g p.1 q.1} (hf : (V'.comp p.2.hom f' : V'.Hom h g (F.obj a) q.1) =
      V'.comp (F.map f) q.2.hom) : HEq (Map.map (Map.conj F y) f) f' := by
  subst hp hq
  exact heq_of_eq ((congrArg (V'.comp (y a).2.inv) hf.symm).trans
    (hom_comp_inv_comp (y a).2.symm f'))

end Conj

/-- Displayed functors with isomorphic values are right exact. -/
theorem IsRexMap.conj {m : SegalGamma} {V V' : Displayed m (Fin 1)} (hV' : V'.IsRexFamily)
    {F : V ⟶ V'} (hF : IsRexMap F) (y : ∀ {i : Fin 1} {k : SegalGamma} {r : m ⟶ k} (x : V.Fib i r),
      Σ y : V'.Fib i r, (Map.fib F i r).obj x ≅ y) : IsRexMap (Map.conj F y) where
  isCocart {i j h k l r g a b f} hf := IsCocart.comp (isCocart_iso (y a).2.symm)
    (IsCocart.comp (hF.isCocart hf) (isCocart_iso (y (r := r ≫ g) b).2))
  preservesFiniteColimits i r := by
    have := hF.preservesFiniteColimits i r
    exact preservesFiniteColimits_of_natIso (Map.conjIso F y i r)
  map_scal {i r} x z := by
    obtain rfl := Subsingleton.elim i 0
    exact (congrArg (V'.comp (y x).2.inv) ((comp_congr (hF.map_scal x z) (y x).2.hom).trans
      (hV'.scal_comp (y x).2.hom z))).trans (hom_comp_inv_comp (y x).2.symm _)

/-- Right exact displayed functors can be given over `⟨0⟩`. -/
theorem IsRexFamily.exists_map_eq {V V' : Displayed (1 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) (F : RexHom V V') (G : RexHom
      (V.restrict (toZero (1 : ℕ)) OrderHom.id) (V'.restrict (toZero (1 : ℕ)) OrderHom.id)) :
    ∃ F' : RexHom V V', Nonempty (F ≅ F') ∧
      (restrictFunctor (toZero (1 : ℕ)) OrderHom.id).map F'.map = G.map := by
  obtain ⟨θ⟩ := (hV.restrict (toZero (1 : ℕ))).nonempty_iso (m := 0)
    (hV'.restrict (toZero (1 : ℕ))) (F := (RexHom.restrict (toZero (1 : ℕ))).obj F) (G := G)
    fun j => j.elim0
  let θ' {k : SegalGamma} (r₀ : @Quiver.Hom SegalGamma _ (0 : ℕ) k) (i : Fin 1)
      (x : V.Fib i (toZero (1 : ℕ) ≫ r₀)) :
      Σ y : V'.Fib i (toZero (1 : ℕ) ≫ r₀), (Map.fib F.map i (toZero (1 : ℕ) ≫ r₀)).obj x ≅ y :=
    ⟨G.map.obj (r := r₀) x, ((RexHom.fib i r₀).mapIso θ).app x⟩
  have key {k : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) k) :
      ∃ y : ∀ (i : Fin 1) (x : V.Fib i r), Σ y : V'.Fib i r, (Map.fib F.map i r).obj x ≅ y,
        ∀ (r₀ : @Quiver.Hom SegalGamma _ (0 : ℕ) k) (e : toZero (1 : ℕ) ≫ r₀ = r),
          y = e ▸ θ' r₀ := by
    by_cases h : ∃ r₀ : @Quiver.Hom SegalGamma _ (0 : ℕ) k, toZero (1 : ℕ) ≫ r₀ = r
    · obtain ⟨r₀, rfl⟩ := h
      refine ⟨θ' r₀, fun r₁ e => ?_⟩
      obtain rfl : r₁ = r₀ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j : Fin 1 => by
        obtain rfl := Subsingleton.elim j 0
        exact r₁.hom.map_point.trans r₀.hom.map_point.symm))
      rfl
    · exact ⟨fun i x => ⟨_, Iso.refl _⟩, fun r₀ e => absurd ⟨r₀, e⟩ h⟩
  choose y hy using @key
  refine ⟨⟨Map.conj F.map fun {i k r} x => y r i x, F.isRexMap.conj hV' _⟩,
    hV.nonempty_iso hV' fun j => Map.conjIso F.map _ 0 _, ?_⟩
  refine Map.ext_of_heq (fun {i k r} x => ?_) fun {i j h k l r g a b} f => ?_
  · exact congrArg Sigma.fst (congrFun₂ (hy _ r rfl) i x)
  · exact Map.conj_map_heq (F := F.map) (y := fun {i k r} x => y r i x)
      (r := toZero (1 : ℕ) ≫ r) (g := g) (f := f) (p := θ' r i a) (q := θ' (r ≫ g) j b)
      (congrFun₂ (hy _ r rfl) i a) (congrFun₂ (hy _ (r ≫ g) rfl) j b) (θ.hom.naturality f)

end FurtherProofs.CatC.Displayed
