import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.Cochains
import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.SimplicialGroup

/-!
# Abelian groups as Segal 2-categories

An abelian group `A` is the group of `2`-morphisms of a `2`-category with one object and one
`1`-morphism.  Its category of `m`-simplices has the normalised `2`-cocycles of the `m`-simplex as
objects and the normalised `1`-cochains as morphisms: a cochain leads from a cocycle to its sum with
the coboundary of the cochain.  Composition is not strict: a `2`-simplex with given edges is any
element of `A`.

* `isSegalNCategory_group`: this is a Segal `2`-category.
* `bijective_elt`: its `2`-morphisms between two `1`-morphisms are the elements of `A`.
-/

open CategoryTheory Limits Opposite Simplicial SSet SimplicialObject

namespace ComplementaryLemmas.SegalPrecategory

section Extension

variable {M : Type} [AddCommMonoid M] {U V : SSet.{0}}

/-- The value of a family of cochains at an edge. -/
def edgeValue (f : families U (cochains M)) (u : U _⦋1⦌) : M := (f.1 (op ⦋1⦌) u).1 (𝟙 ⦋1⦌)

theorem edgeValue_map (f : families U (cochains M)) {m : SimplexCategoryᵒᵖ} (u : U.obj m)
    (e : ⦋1⦌ ⟶ m.unop) : edgeValue f (U.map e.op u) = (f.1 m u).1 e :=
  (congrArg (fun c : cochainSubmonoid M ⦋1⦌ ↦ c.1 (𝟙 ⦋1⦌)) (f.2 e.op u)).trans
    (congrArg (f.1 m u).1 (Category.id_comp e))

open Classical in
/-- A family of normalised cochains extends along every monomorphism of simplicial sets, by zero. -/
theorem surjective_restrictFamilies_cochains (i : U ⟶ V)
    (hi : Function.Injective (i.app (op ⦋1⦌))) :
    Function.Surjective (restrictFamilies (cochains M) i) := by
  intro f
  let c : V _⦋1⦌ → M := fun v ↦ if h : ∃ u, i.app _ u = v then edgeValue f h.choose else 0
  have hc : ∀ u, c (i.app _ u) = edgeValue f u := fun u ↦ by
    have h : ∃ u', i.app _ u' = i.app _ u := ⟨u, rfl⟩
    simp only [c, dif_pos h]
    exact congrArg (edgeValue f) (hi h.choose_spec)
  refine ⟨⟨fun m v ↦ ⟨fun e ↦ c (V.map e.op v), fun a ↦ ?_⟩, fun m m' θ v ↦ ?_⟩, ?_⟩
  · change c (V.map (SimplexCategory.const ⦋1⦌ m.unop a).op v) = 0
    by_cases h : ∃ u, i.app _ u = V.map (SimplexCategory.const ⦋1⦌ m.unop a).op v
    · obtain ⟨u, hu⟩ := h
      let r : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0
      have hr : U.map r.op u = u := hi (by
        rw [NatTrans.naturality_apply, hu, ← Functor.map_comp_apply]
        rfl)
      rw [← hu, hc, ← hr, edgeValue_map f (m := op ⦋1⦌) u r]
      exact (f.1 _ u).2 0
    · simp only [c, dif_neg h]
  · refine Subtype.ext (funext fun e ↦ ?_)
    exact congrArg c (Functor.map_comp_apply V θ e.op v).symm
  · refine Subtype.ext (funext fun m ↦ funext fun u ↦ Subtype.ext (funext fun e ↦ ?_))
    refine (congrArg c (NatTrans.naturality_apply i e.op u).symm).trans ?_
    rw [hc, edgeValue_map]

end Extension

section Coboundary

variable (A : Type) [AddCommGroup A]

/-- The coboundary of a normalised `1`-cochain of a simplex, a function of its triangles. -/
def coboundary (m : SimplexCategory) : cochainSubmonoid A m →+ ((⦋2⦌ ⟶ m) → A) where
  toFun c s := c.1 (SimplexCategory.δ 2 ≫ s) + c.1 (SimplexCategory.δ 0 ≫ s) -
    c.1 (SimplexCategory.δ 1 ≫ s)
  map_zero' := funext fun _ ↦ by
    change (0 : A) + 0 - 0 = 0
    rw [add_zero, sub_zero]
  map_add' c d := funext fun s ↦ by
    change c.1 _ + d.1 _ + (c.1 _ + d.1 _) - (c.1 _ + d.1 _) =
      c.1 _ + c.1 _ - c.1 _ + (d.1 _ + d.1 _ - d.1 _)
    abel

/-- The simplicial abelian group of the coboundaries of the normalised `1`-cochains of simplices,
that is of their normalised `2`-cocycles. -/
def coboundaries : SimplicialObject AddCommMonCat.{0} where
  obj m := AddCommMonCat.of (AddMonoidHom.mrange (coboundary A m.unop))
  map θ := AddCommMonCat.ofHom
    { toFun z := ⟨fun s ↦ z.1 (s ≫ θ.unop), by
        obtain ⟨_, c, rfl⟩ := z
        exact ⟨((cochains A).map θ).hom c, rfl⟩⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := AddCommMonCat.hom_ext (AddMonoidHom.ext fun z ↦
    Subtype.ext (funext fun s ↦ congrArg z.1 (Category.comp_id s)))
  map_comp _ _ := rfl

/-- The coboundary, as a map of simplicial abelian groups. -/
def coboundaryMap : cochains A ⟶ coboundaries A where
  app m := AddCommMonCat.ofHom (coboundary A m.unop).mrangeRestrict
  naturality _ _ _ := rfl

instance subsingleton_cochains_zero : Subsingleton ((cochains A).obj (op ⦋0⦌)) where
  allEq c d := Subtype.ext (funext fun e ↦ by
    have h : e = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
    rw [h]
    exact (c.2 0).trans (d.2 0).symm)

instance subsingleton_coboundaries_zero : Subsingleton ((coboundaries A).obj (op ⦋0⦌)) where
  allEq := by
    rintro ⟨_, c, rfl⟩ ⟨_, d, rfl⟩
    exact Subtype.ext (congrArg (coboundary A ⦋0⦌)
      (Subsingleton.elim (α := (cochains A).obj (op ⦋0⦌)) c d))

variable {A} {W : SSet.{0}}

/-- The inclusion of `1`-cocycles in `1`-cochains. -/
def cocycleInclusion : cocycles A ⟶ cochains A where
  app _ := AddCommMonCat.ofHom
    { toFun c := ⟨c.1, c.2.1⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality _ _ _ := rfl

theorem injective_mapFamilies_cocycleInclusion :
    Function.Injective (mapFamilies W (cocycleInclusion (A := A))) := fun _ _ h ↦
  Subtype.ext (funext fun j ↦ funext fun x ↦ Subtype.ext
    (congrArg (fun φ : families W (cochains A) ↦ (φ.1 j x).1) h))

theorem coboundary_cocycleInclusion (f : families W (cocycles A)) :
    mapFamilies W (coboundaryMap A) (mapFamilies W cocycleInclusion f) = 0 :=
  Subtype.ext (funext fun j ↦ funext fun x ↦ Subtype.ext (funext fun s ↦
    sub_eq_zero.2 ((f.1 j x).2.2 s).symm))

/-- A family of cochains without coboundary is a family of cocycles. -/
theorem exists_cocycles (f : families W (cochains A))
    (hf : mapFamilies W (coboundaryMap A) f = 0) :
    ∃ g : families W (cocycles A), mapFamilies W cocycleInclusion g = f := by
  refine ⟨⟨fun j x ↦ ⟨(f.1 j x).1, (f.1 j x).2, fun s ↦ ?_⟩, fun j j' θ x ↦ ?_⟩, rfl⟩
  · exact (sub_eq_zero.1 (congrArg (fun φ : families W (coboundaries A) ↦ (φ.1 j x).1 s) hf)).symm
  · exact Subtype.ext (congrArg (fun c : cochainSubmonoid A j'.unop ↦ c.1) (f.2 θ x))

theorem exists_neg_cochains (f : families W (cochains A)) : ∃ g, f + g = 0 :=
  ⟨⟨fun j x ↦ ⟨fun e ↦ -(f.1 j x).1 e, fun i ↦ neg_eq_zero.2 ((f.1 j x).2 i)⟩, fun _ _ θ x ↦
    Subtype.ext (funext fun e ↦ congrArg (fun c ↦ -c.1 e) (f.2 θ x))⟩,
    Subtype.ext (funext fun _ ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ add_neg_cancel _))⟩

theorem exists_neg_coboundaries (m : SimplexCategoryᵒᵖ) (z : (coboundaries A).obj m) :
    ∃ w, z + w = 0 := by
  obtain ⟨_, c, rfl⟩ := z
  let d : cochainSubmonoid A m.unop := ⟨-c.1, fun i ↦ neg_eq_zero.2 (c.2 i)⟩
  have h : c + d = 0 := Subtype.ext (add_neg_cancel c.1)
  exact ⟨⟨_, d, rfl⟩, Subtype.ext ((map_add (coboundary A m.unop) c d).symm.trans
    ((congrArg _ h).trans (map_zero _)))⟩

/-- Every family of coboundaries on a simplex is the coboundary of a family. -/
theorem surjective_mapFamilies_coboundaryMap (n : ℕ) :
    Function.Surjective (mapFamilies (Δ[n] : SSet.{0}) (coboundaryMap A)) := by
  intro z
  obtain ⟨c, hc⟩ := (z.1 (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).2
  refine ⟨simplexFamily (Z := cochains A) c, Subtype.ext (funext fun m ↦ funext fun x ↦ ?_)⟩
  have h : (Δ[n] : SSet.{0}).map (stdSimplex.objEquiv x).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = x := by
    rw [stdSimplex.map_apply, Equiv.apply_symm_apply]
    exact stdSimplex.objEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (Category.comp_id _))
  refine Eq.trans ?_ (congrArg (z.1 m) h)
  refine Eq.trans ?_ (z.2 (stdSimplex.objEquiv x).op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).symm
  have hc' : (coboundary A ⦋n⦌).mrangeRestrict c =
      z.1 (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) := Subtype.ext hc
  exact congrArg ((coboundaries A).map (stdSimplex.objEquiv x).op).hom hc'

theorem isIsofibration_restrictFunctor_coboundaryMap {V : SSet.{0}} (i : W ⟶ V)
    (hi : Function.Injective (i.app (op ⦋1⦌))) :
    (restrictFunctor (coboundaryMap A) i).IsIsofibration := by
  intro x y e
  obtain ⟨c, hc⟩ := surjective_restrictFamilies_cochains i hi (ActionCat.elt e.hom)
  obtain ⟨d, hd⟩ := exists_neg_cochains c
  let y' : ActionCat (mapFamilies V (coboundaryMap A)) :=
    ⟨x.val + mapFamilies V (coboundaryMap A) c⟩
  let e' : x ≅ y' :=
    { hom := ActionCat.homMk c rfl
      inv := ActionCat.homMk d (by
        change x.val + _ + _ = x.val
        rw [add_assoc, ← map_add, hd, map_zero, add_zero])
      hom_inv_id := ActionCat.hom_ext hd
      inv_hom_id := ActionCat.hom_ext ((add_comm _ _).trans hd) }
  refine ⟨y', e', ?_, ActionCat.hom_ext ((ActionCat.elt_comp_eqToHom _ _).trans hc)⟩
  refine congrArg ActionCat.mk (Eq.trans ?_ e.hom.2)
  refine (map_add (restrictFamilies (coboundaries A) i) _ _).trans ?_
  exact congrArg (_ + mapFamilies W (coboundaryMap A) ·) hc

/-- Let `c` be a family of cochains on an inner horn whose coboundary is that of the restriction of
a family `d` on the simplex. Then `c` extends to a family on the simplex with the coboundary of
`d`. -/
theorem exists_extension_of_coboundary {n : ℕ} {k : Fin (n + 3)} (h0 : 0 < k)
    (hn : k < Fin.last (n + 2)) (c : families (horn.{0} (n + 2) k : SSet.{0}) (cochains A))
    (d : families (Δ[n + 2] : SSet.{0}) (cochains A))
    (h : mapFamilies _ (coboundaryMap A) c =
      mapFamilies _ (coboundaryMap A) (restrictFamilies _ (horn.{0} (n + 2) k).ι d)) :
    ∃ c', restrictFamilies _ (horn.{0} (n + 2) k).ι c' = c ∧
      mapFamilies _ (coboundaryMap A) c' = mapFamilies _ (coboundaryMap A) d := by
  obtain ⟨d', hd'⟩ := exists_neg_cochains d
  have hd'' : restrictFamilies (cochains A) (horn.{0} (n + 2) k).ι d +
      restrictFamilies (cochains A) (horn.{0} (n + 2) k).ι d' = 0 := by
    rw [← map_add, hd', map_zero]
  obtain ⟨u, hu⟩ := exists_cocycles (c + restrictFamilies _ (horn.{0} (n + 2) k).ι d') (by
    rw [map_add, h, ← map_add, hd'', map_zero])
  obtain ⟨v, hv⟩ := (bijective_restrictFamilies_cocycles h0 hn).2 u
  refine ⟨d + mapFamilies _ cocycleInclusion v, ?_, ?_⟩
  · have h1 : restrictFamilies (cochains A) (horn.{0} (n + 2) k).ι
        (mapFamilies _ cocycleInclusion v) = c + restrictFamilies _ (horn.{0} (n + 2) k).ι d' :=
      (congrArg (mapFamilies _ cocycleInclusion) hv).trans hu
    rw [map_add, h1, add_left_comm, hd'', add_zero]
  · rw [map_add, coboundary_cocycleInclusion, add_zero]

/-- Two families of cochains on a simplex with the same coboundary agree if they agree on an inner
horn. -/
theorem eq_of_coboundary_eq {n : ℕ} {k : Fin (n + 3)} (h0 : 0 < k) (hn : k < Fin.last (n + 2))
    (c d : families (Δ[n + 2] : SSet.{0}) (cochains A))
    (h : mapFamilies _ (coboundaryMap A) c = mapFamilies _ (coboundaryMap A) d)
    (h' : restrictFamilies _ (horn.{0} (n + 2) k).ι c =
      restrictFamilies _ (horn.{0} (n + 2) k).ι d) : c = d := by
  obtain ⟨d', hd'⟩ := exists_neg_cochains d
  obtain ⟨u, hu⟩ := exists_cocycles (c + d') (by rw [map_add, h, ← map_add, hd', map_zero])
  have h1 : u = 0 := by
    refine (bijective_restrictFamilies_cocycles h0 hn).1 ?_
    refine injective_mapFamilies_cocycleInclusion ?_
    refine (congrArg (restrictFamilies (cochains A) (horn.{0} (n + 2) k).ι) hu).trans ?_
    rw [map_add, h', ← map_add, hd']
    rfl
  have h2 : c + d' = 0 := by rw [← hu, h1, map_zero]
  calc c = c + (d + d') := by rw [hd', add_zero]
    _ = d + (c + d') := add_left_comm _ _ _
    _ = d := by rw [h2, add_zero]

theorem eq_of_add_eq {P : Type} [AddCommMonoid P] {z w p q : P} (h : z + w = 0)
    (h' : z + p = z + q) : p = q := by
  rw [← zero_add p, ← h, add_right_comm, h', add_right_comm, h, zero_add]

variable (A) in
/-- Every abelian group `A` gives a Segal `2`-category with one object, one `1`-morphism and the
elements of `A` as its `2`-morphisms. -/
theorem isSegalNCategory_group : IsSegalNCategory 2 (twoPrecategory (coboundaryMap A)) := by
  refine isSegalNCategory_twoPrecategory _
    (fun n ↦ isIsofibration_restrictFunctor_coboundaryMap _ ?_) fun n k h0 hn ↦ ?_
  · exact fun _ _ h ↦ Subtype.ext h
  · refine ⟨⟨fun {x y} g ↦ ?_⟩, ⟨fun {x y f g} h ↦ ?_⟩, fun x ↦ ?_⟩
    · obtain ⟨a, ha⟩ := surjective_mapFamilies_coboundaryMap (n + 2) x.val
      obtain ⟨b, hb⟩ := surjective_mapFamilies_coboundaryMap (n + 2) y.val
      obtain ⟨a', ha'⟩ := exists_neg_cochains a
      have h1 : x.val + mapFamilies _ (coboundaryMap A) a' = 0 := by
        rw [← ha, ← map_add, ha', map_zero]
      have h2 : x.val + mapFamilies _ (coboundaryMap A) (b + a') = y.val := by
        rw [← ha, ← hb, ← map_add, add_left_comm, ha', add_zero]
      have h3 : mapFamilies _ (coboundaryMap A) (ActionCat.elt g) =
          mapFamilies _ (coboundaryMap A) (restrictFamilies _ (horn.{0} (n + 2) k).ι (b + a')) := by
        refine eq_of_add_eq (z := restrictFamilies _ (horn.{0} (n + 2) k).ι x.val)
          (w := restrictFamilies _ (horn.{0} (n + 2) k).ι (mapFamilies _ (coboundaryMap A) a'))
          ?_ ?_
        · rw [← map_add, h1, map_zero]
        · exact g.2.trans ((congrArg (restrictFamilies _ (horn.{0} (n + 2) k).ι) h2.symm).trans
            (map_add _ _ _))
      obtain ⟨c, hc, hc'⟩ := exists_extension_of_coboundary h0 hn (ActionCat.elt g) (b + a') h3
      exact ⟨ActionCat.homMk c (by rw [hc', h2]), ActionCat.hom_ext hc⟩
    · obtain ⟨a, ha⟩ := surjective_mapFamilies_coboundaryMap (n + 2) x.val
      obtain ⟨a', ha'⟩ := exists_neg_cochains a
      have h1 : x.val + mapFamilies _ (coboundaryMap A) a' = 0 := by
        rw [← ha, ← map_add, ha', map_zero]
      exact ActionCat.hom_ext (eq_of_coboundary_eq h0 hn _ _
        (eq_of_add_eq h1 (f.2.trans g.2.symm)) (congrArg ActionCat.elt h))
    · obtain ⟨z, hz⟩ := surjective_restrictFamilies_horn (exists_neg_coboundaries _) x.val
      exact ⟨⟨z⟩, congrArg ActionCat.mk hz⟩

/-- The `2`-morphisms of the Segal `2`-category of an abelian group `A` between two `1`-morphisms
are the elements of `A`. -/
theorem bijective_elt (x y : ActionCat ((coboundaryMap A).app (op ⦋1⦌)).hom) :
    Function.Bijective fun f : x ⟶ y ↦ (ActionCat.elt f).1 (𝟙 ⦋1⦌) := by
  have h0 (c : cochainSubmonoid A ⦋1⦌) : coboundary A ⦋1⦌ c = 0 :=
    funext fun s ↦ sub_eq_zero.2 (cochain_add c s).symm
  have h (z : (coboundaries A).obj (op ⦋1⦌)) : z = 0 := by
    obtain ⟨_, c, rfl⟩ := z
    exact Subtype.ext (h0 c)
  refine ⟨fun f g hfg ↦ ActionCat.hom_ext (cochain_ext hfg), fun a ↦ ?_⟩
  exact ⟨ActionCat.homMk (cochainOf a) ((h _).trans (h _).symm), cochainOf_id a⟩

end Coboundary

end ComplementaryLemmas.SegalPrecategory
