import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# The coCartesian edges of the finite families of types with the cartesian product

An edge of the nerve of the category of finite families of types, with the morphisms of the
cartesian product, is coCartesian over the nerve of pointed finite sets exactly when its maps
out of the products over the fibres are bijections: such an edge and the morphism to the
pushforward along its pointed map factor through each other over the identity, by morphisms
inverse to each other.

* `InfinityCat.TypeProd.bijective_map_of_existsUnique`: the maps of a morphism that is
  coCartesian in the sense of ordinary category theory are bijections.
* `InfinityCat.TypeProd.isCoCartesianEdge_mk₁_iff`: the characterisation.
* `InfinityCat.TypeProd.nonempty_equiv_of_isCoCartesianEdge`: two coCartesian edges out of the
  same family over the same pointed map, to families with one member, have targets in
  bijection.
* `InfinityCat.TypeProd.nonempty_prod_equiv_of_isCoCartesianEdge`: a tensor product of two
  types is in bijection with their type of pairs.
* `InfinityCat.TypeProd.nonempty_equiv_punit_of_isCoCartesianEdge`: a unit object has exactly
  one element.
* `InfinityCat.TypeProd.exists_eq_single_of_isInvertibleEdge`: a vertex equivalent to a family
  with one member is a family with one member, in bijection with it.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace TypeProd

/-- Equal morphisms of families of types have the same maps out of the products over the
fibres. -/
theorem map_eq_of_eq {X Y : TypeProd} {f g : X ⟶ Y} (e : f = g) (j : Fin Y.card)
    (x : ∀ i, f.index i = some j → X.mem i) :
    f.map j x = g.map j fun i hi => x i (by rw [e]; exact hi) := by
  subst e
  rfl

/-- The maps out of the products over the fibres of a morphism of families of types that is
coCartesian over pointed finite sets in the sense of ordinary category theory are bijections:
the morphism and the morphism to the pushforward along its map of index sets factor through
each other by morphisms over the identity, inverse to each other. -/
theorem bijective_map_of_existsUnique {X Y : TypeProd} (f : X ⟶ Y)
    (h : ∀ ⦃Z : TypeProd⦄ (g : X ⟶ Z) (u : index.obj Y ⟶ index.obj Z),
      index.map f ≫ u = index.map g → ∃! k : Y ⟶ Z, index.map k = u ∧ f ≫ k = g)
    (j : Fin Y.card) : Function.Bijective (f.map j) := by
  let t : X ⟶ push f.index X.mem := toPush f.index X.mem
  have ht := existsUnique_of_bijective t fun _ => Function.bijective_id
  obtain ⟨a, ⟨ha1, ha2⟩, -⟩ := h t (𝟙 (index.obj Y)) (Category.comp_id _)
  obtain ⟨b, ⟨hb1, hb2⟩, -⟩ := ht f (𝟙 (index.obj Y)) (Category.comp_id _)
  have e1 : a ≫ b = 𝟙 Y := by
    obtain ⟨k, -, hk⟩ := h f (𝟙 (index.obj Y)) (Category.comp_id _)
    rw [hk (a ≫ b) ⟨(index.map_comp a b).trans (by rw [ha1, hb1]; exact Category.comp_id _),
      by rw [← Category.assoc, ha2, hb2]⟩, hk (𝟙 Y) ⟨index.map_id Y, Category.comp_id _⟩]
  have e2 : b ≫ a = 𝟙 (push f.index X.mem) := by
    obtain ⟨k, -, hk⟩ := ht t (𝟙 (index.obj Y)) (Category.comp_id _)
    rw [hk (b ≫ a) ⟨(index.map_comp b a).trans (by rw [ha1, hb1]; exact Category.comp_id _),
      by rw [← Category.assoc, hb2, ha2]⟩, hk (𝟙 _) ⟨index.map_id _, Category.comp_id _⟩]
  obtain ⟨ai, am⟩ := a
  obtain ⟨bi, bm⟩ := b
  obtain rfl : ai = some := ha1
  obtain rfl : bi = some := hb1
  refine Function.bijective_iff_has_inverse.2
    ⟨fun y => am j fun j' hj' => (Option.some.inj hj') ▸ y, fun x => ?_, fun y => ?_⟩
  · refine (congrArg (am j) (funext fun j' => funext fun hj' => ?_)).trans
      (map_eq_of_eq e2 j fun j' (hj' : some j' = some j) => (Option.some.inj hj') ▸ x)
    obtain rfl := Option.some.inj hj'
    refine (map_eq_of_eq hb2.symm j' x).trans ?_
    change bm j' _ = bm j' _
    congr 1
    funext j'' hj''
    obtain rfl := Option.some.inj hj''
    rfl
  · refine (map_eq_of_eq hb2.symm j _).trans (Eq.trans ?_
      (map_eq_of_eq e1 j fun j' (hj' : some j' = some j) => (Option.some.inj hj') ▸ y))
    change bm j _ = bm j _
    congr 1
    funext j' hj'
    obtain rfl := Option.some.inj hj'
    rfl

/-- An edge of the finite families of types with the morphisms of the cartesian product is
coCartesian over the nerve of pointed finite sets exactly when its maps out of the products
over the fibres are bijections. -/
theorem isCoCartesianEdge_mk₁_iff {X Y : TypeProd} (f : X ⟶ Y) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) ↔ ∀ j, Function.Bijective (f.map j) :=
  ⟨fun hf => bijective_map_of_existsUnique f ((isCoCartesianEdge_nerveMap_mk₁_iff index f).1 hf),
    isCoCartesianEdge_of_bijective f⟩

/-- Two coCartesian edges out of the same family of types over the same pointed map, to families
with one member, have targets in bijection: both are the product over the fibre. -/
theorem nonempty_equiv_of_isCoCartesianEdge {W : TypeProd} {A B : Type} (f : W ⟶ single.obj A)
    (g : W ⟶ single.obj B) (hf : IsCoCartesianEdge proj (ComposableArrows.mk₁ f))
    (hg : IsCoCartesianEdge proj (ComposableArrows.mk₁ g)) (h : f.index = g.index) :
    Nonempty (A ≃ B) := by
  obtain ⟨α, φ⟩ := f
  obtain ⟨β, ψ⟩ := g
  obtain rfl : α = β := h
  exact ⟨(Equiv.ofBijective _ ((isCoCartesianEdge_mk₁_iff _).1 hf (0 : Fin 1))).symm.trans
    (Equiv.ofBijective _ ((isCoCartesianEdge_mk₁_iff _).1 hg (0 : Fin 1)))⟩

/-- An edge of the nerve of finite families of types whose source lies over `⟨n⟩` and whose
target is the family with the one member `Z` is the edge of a morphism from a family of `n`
types. -/
theorem exists_eq_mk₁_of_δ {n : ℕ} {Z : Type} (e : (nerve TypeProd) _⦋1⦌)
    (h1 : proj.app _ ((nerve TypeProd).δ 1 e) = NFin.pt n)
    (h0 : (nerve TypeProd).δ 0 e = nerveEquiv.symm (single.obj Z)) :
    ∃ (M : Fin n → Type) (f : (fam n).obj M ⟶ single.obj Z), e = ComposableArrows.mk₁ f := by
  obtain ⟨W, W', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : W' = single.obj Z := congrArg (fun s : ComposableArrows TypeProd 0 => s.obj 0) h0
  obtain ⟨m, M⟩ := W
  obtain rfl : m = n := congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) h1
  exact ⟨M, f, rfl⟩

/-- The map of index sets of a morphism of families of types whose edge lies over the edge of a
pointed map is that pointed map. -/
theorem index_eq_of_proj_app_mk₁ {X Y : TypeProd} (f : X ⟶ Y) (α : index.obj X ⟶ index.obj Y)
    (h : proj.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ α) : f.index = α :=
  mk₁_injective ((nerveMap_app_mk₁ index f).symm.trans h)

/-- A tensor product of two types for the cartesian product is in bijection with their type of
pairs.  Let `e₁` and `e₂` be coCartesian edges out of one vertex over the pointed maps `ρ¹` and
`ρ²` from `⟨2⟩` to `⟨1⟩`, to the types `X` and `Y`, and `e` a coCartesian edge out of the same
vertex over the pointed map that folds `⟨2⟩` onto `⟨1⟩`, to the type `Z`; then `Z` is in
bijection with `X × Y`. -/
theorem nonempty_prod_equiv_of_isCoCartesianEdge {X Y Z : Type} (e e₁ e₂ : (nerve TypeProd) _⦋1⦌)
    (he : IsCoCartesianEdge proj e) (he₁ : IsCoCartesianEdge proj e₁)
    (he₂ : IsCoCartesianEdge proj e₂) (h1 : (nerve TypeProd).δ 1 e₁ = (nerve TypeProd).δ 1 e)
    (h2 : (nerve TypeProd).δ 1 e₂ = (nerve TypeProd).δ 1 e)
    (hp : proj.app _ e = (NFin.fold 2).edge) (hp₁ : proj.app _ e₁ = (NFin.rho 2 0).edge)
    (hp₂ : proj.app _ e₂ = (NFin.rho 2 1).edge)
    (h0 : (nerve TypeProd).δ 0 e = nerveEquiv.symm (single.obj Z))
    (h0₁ : (nerve TypeProd).δ 0 e₁ = nerveEquiv.symm (single.obj X))
    (h0₂ : (nerve TypeProd).δ 0 e₂ = nerveEquiv.symm (single.obj Y)) : Nonempty (X × Y ≃ Z) := by
  have hs : proj.app _ ((nerve TypeProd).δ 1 e) = NFin.pt 2 :=
    (SSet.δ_naturality_apply proj 1 e).trans ((congrArg (NFin.δ 1) hp).trans (NFin.fold 2).src_eq)
  obtain ⟨M, f, rfl⟩ := exists_eq_mk₁_of_δ e hs h0
  obtain ⟨M₁, f₁, rfl⟩ := exists_eq_mk₁_of_δ e₁ (by rw [h1]; exact hs) h0₁
  obtain ⟨M₂, f₂, rfl⟩ := exists_eq_mk₁_of_δ e₂ (by rw [h2]; exact hs) h0₂
  obtain rfl : M = M₁ := (fam_obj_injective 2
    (congrArg (fun s : ComposableArrows TypeProd 0 => s.obj 0) h1)).symm
  obtain rfl : M = M₂ := (fam_obj_injective 2
    (congrArg (fun s : ComposableArrows TypeProd 0 => s.obj 0) h2)).symm
  obtain ⟨a⟩ := nonempty_equiv_of_isCoCartesianEdge f₁ (evalHom 0 M) he₁
    (isCoCartesianEdge_evalHom 0 M) (index_eq_of_proj_app_mk₁ f₁ _ hp₁)
  obtain ⟨b⟩ := nonempty_equiv_of_isCoCartesianEdge f₂ (evalHom 1 M) he₂
    (isCoCartesianEdge_evalHom 1 M) (index_eq_of_proj_app_mk₁ f₂ _ hp₂)
  obtain ⟨c⟩ := nonempty_equiv_of_isCoCartesianEdge (prodHom M) f (isCoCartesianEdge_prodHom M)
    he (index_eq_of_proj_app_mk₁ f _ hp).symm
  exact ⟨(a.prodCongr b).trans c⟩

/-- A unit object of the types with the cartesian product has exactly one element: the target
of a coCartesian edge whose source lies over `⟨0⟩` and whose target is the type `Z` is in
bijection with the one-point type. -/
theorem nonempty_equiv_punit_of_isCoCartesianEdge {Z : Type} (e : (nerve TypeProd) _⦋1⦌)
    (he : IsCoCartesianEdge proj e) (h0 : (nerve TypeProd).δ 0 e = nerveEquiv.symm (single.obj Z))
    (h1 : proj.app _ ((nerve TypeProd).δ 1 e) = NFin.pt 0) : Nonempty (Z ≃ PUnit.{1}) := by
  obtain ⟨M, f, rfl⟩ := exists_eq_mk₁_of_δ e h1 h0
  obtain rfl : M = fun i => i.elim0 := funext fun i => i.elim0
  exact nonempty_equiv_of_isCoCartesianEdge f unitHom he isCoCartesianEdge_unitHom
    (funext fun i => i.elim0)

/-- The maps out of the products over the fibres of an isomorphism of families of types are
bijections. -/
theorem bijective_map_of_isIso {X Y : TypeProd} (f : X ⟶ Y) [IsIso f] (j : Fin Y.card) :
    Function.Bijective (f.map j) :=
  bijective_map_of_existsUnique f (fun Z g u hu => ⟨inv f ≫ g,
    ⟨by rw [index.map_comp, ← hu, ← Category.assoc, ← index.map_comp, IsIso.inv_hom_id,
      index.map_id, Category.id_comp], IsIso.hom_inv_id_assoc f g⟩,
    fun k hk => by rw [← hk.2, IsIso.inv_hom_id_assoc]⟩) j

/-- A vertex of the nerve of finite families of types with an invertible edge to the family
with the one member `T` is itself a family with one member, which is in bijection with `T`:
an invertible edge of this nerve is an isomorphism of families, whose map of index sets is a
bijection and whose maps out of the products over the fibres are bijections. -/
theorem exists_eq_single_of_isInvertibleEdge {x : (nerve TypeProd) _⦋0⦌} {T : Type}
    (ε : Edge x (nerveEquiv.symm (single.obj T))) (hε : IsInvertibleEdge ε) :
    ∃ S : Type, x = nerveEquiv.symm (single.obj S) ∧ Nonempty (S ≃ T) := by
  obtain ⟨W, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective ε
  have : IsIso f := isIso_of_isInvertibleEdge_edgeMk f hε
  obtain ⟨m, M⟩ := W
  have key : ∀ i : Fin m, f.index i = some (0 : Fin 1) ∧ (inv f).index (0 : Fin 1) = some i :=
    fun i => by
      obtain ⟨j, hj, hj'⟩ : ∃ j : Fin 1, f.index i = some j ∧ (inv f).index j = some i :=
        Option.bind_eq_some_iff.1 (congrFun (congrArg Hom.index (IsIso.hom_inv_id f)) i)
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact ⟨hj, hj'⟩
  obtain ⟨i₀, hi₀, -⟩ := Option.bind_eq_some_iff.1
    (congrFun (congrArg Hom.index (IsIso.inv_hom_id f)) (0 : Fin 1))
  have hm : Fintype.card (Fin m) = 1 := Fintype.card_eq_one_iff.2
    ⟨i₀, fun i => Option.some.inj ((key i).2.symm.trans hi₀)⟩
  obtain rfl : m = 1 := (Fintype.card_fin m).symm.trans hm
  refine ⟨M 0, congrArg nerveEquiv.symm (congrArg (TypeProd.mk 1)
    (funext fun i => congrArg M (Subsingleton.elim i 0))), ?_⟩
  exact nonempty_equiv_of_isCoCartesianEdge (evalHom 0 M) f (isCoCartesianEdge_evalHom 0 M)
    ((isCoCartesianEdge_mk₁_iff f).2 (bijective_map_of_isIso f))
    (funext fun i : Fin 1 => (if_pos (Subsingleton.elim i 0)).trans (key i).1.symm)

end TypeProd

end InfinityCat
