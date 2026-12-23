import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.PathArrow

/-!
# The homotopy category of a Segal space on its points

For a Segal space `Z` the points of `Z_0` and the path components of the spaces of arrows form a
category, whose composition is the one of `HigherCat.HoArrow.IsComposite`.  A map of Segal spaces
gives a functor, and a path in `Z_0` gives an isomorphism.  This is the form of the homotopy
category in which 2-cells of a bisimplicial space are pasted.

## Main definitions and results

* `HigherCat.HoPoint hZ`: the category, with `HigherCat.HoPoint.arrow` into `HigherCat.HoArrow Z`.
* `HigherCat.HoPoint.map φ`: the functor of a map, with `map_id` and `map_comp`.
* `HigherCat.HoPoint.nonempty_iso_of_π₀_eq`: points in one path component are isomorphic.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- A point of level `0` of a Segal space, as an object of its homotopy category. -/
structure HoPoint {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z) : Type u where
  /-- The point. -/
  point : (Z _⦋0⦌) _⦋0⦌

namespace HoPoint

variable {Z Z' Z'' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'}
  {hZ'' : IsSegalSpace Z''}

/-- The composite of two classes of arrows of a Segal space, the unique one given by the
composition witnesses. -/
noncomputable def composite (hZ : IsSegalSpace Z) {x y z : (Z _⦋0⦌) _⦋0⦌}
    (u : SSet.π₀ (mapSpace Z x y)) (v : SSet.π₀ (mapSpace Z y z)) : SSet.π₀ (mapSpace Z x z) :=
  (existsUnique_isComposite_of_isSegalSpace Z hZ u v).exists.choose

/-- The composite is a composite. -/
theorem isComposite_composite (hZ : IsSegalSpace Z) {x y z : (Z _⦋0⦌) _⦋0⦌}
    (u : SSet.π₀ (mapSpace Z x y)) (v : SSet.π₀ (mapSpace Z y z)) :
    HigherCat.IsComposite Z u v (composite hZ u v) :=
  (existsUnique_isComposite_of_isSegalSpace Z hZ u v).exists.choose_spec

/-- Every composite is the composite. -/
theorem composite_eq (hZ : IsSegalSpace Z) {x y z : (Z _⦋0⦌) _⦋0⦌}
    {u : SSet.π₀ (mapSpace Z x y)} {v : SSet.π₀ (mapSpace Z y z)} {w : SSet.π₀ (mapSpace Z x z)}
    (h : HigherCat.IsComposite Z u v w) : composite hZ u v = w :=
  (existsUnique_isComposite_of_isSegalSpace Z hZ u v).unique (isComposite_composite hZ u v) h

/-- The homotopy category: morphisms are path components of the spaces of arrows. -/
noncomputable instance category : Category.{u} (HoPoint hZ) where
  Hom p q := SSet.π₀ (mapSpace Z p.point q.point)
  id p := SSet.π₀.mk (mapSpace.idPoint Z p.point)
  comp f g := composite hZ f g
  id_comp f := composite_eq hZ (isComposite_idPoint_left Z (hZ.1 0) f)
  comp_id f := composite_eq hZ (isComposite_idPoint_right Z (hZ.1 0) f)
  assoc f g h := (composite_eq hZ (isComposite_assoc_of_isSegalSpace Z hZ
    (isComposite_composite hZ f g) (isComposite_composite hZ _ h)
    (isComposite_composite hZ g h))).symm

/-- A morphism, as an arrow of the homotopy category with its ends. -/
noncomputable def arrow {p q : HoPoint hZ} (f : p ⟶ q) : HoArrow Z :=
  ⟨p.point, q.point, f⟩

/-- Parallel morphisms with the same arrow are equal. -/
theorem arrow_injective {p q : HoPoint hZ} : Function.Injective (arrow : (p ⟶ q) → HoArrow Z) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2

/-- Every arrow with the given ends is the arrow of a morphism. -/
theorem exists_arrow_eq (u : HoArrow Z) {p q : HoPoint hZ} (hs : u.src = p.point)
    (ht : u.tgt = q.point) : ∃ f : p ⟶ q, arrow f = u := by
  obtain ⟨x, y, c⟩ := u
  obtain rfl : x = p.point := hs
  obtain rfl : y = q.point := ht
  exact ⟨c, rfl⟩

/-- The arrow of an identity is the identity arrow. -/
theorem arrow_id (p : HoPoint hZ) : arrow (𝟙 p) = HoArrow.id p.point := rfl

/-- The arrow of an identification of objects is the identity arrow. -/
theorem arrow_eqToHom {p q : HoPoint hZ} (h : p = q) :
    arrow (eqToHom h) = HoArrow.id p.point := by
  subst h
  rfl

/-- The arrow of a composite is a composite of the arrows. -/
theorem isComposite_arrow {p q r : HoPoint hZ} (f : p ⟶ q) (g : q ⟶ r) :
    HoArrow.IsComposite (arrow f) (arrow g) (arrow (f ≫ g)) :=
  ⟨_, _, _, f, g, f ≫ g, isComposite_composite hZ f g, rfl, rfl, rfl⟩

/-- The arrows of three morphisms are in the composition relation exactly when the third is the
composite. -/
theorem isComposite_arrow_iff {p q r : HoPoint hZ} (f : p ⟶ q) (g : q ⟶ r) (h : p ⟶ r) :
    HoArrow.IsComposite (arrow f) (arrow g) (arrow h) ↔ f ≫ g = h := by
  refine ⟨?_, fun e => e ▸ isComposite_arrow f g⟩
  rintro ⟨x, y, z, a, b, c, hc, ea, eb, ec⟩
  obtain ⟨rfl, ea⟩ := Sigma.mk.inj ea
  obtain ⟨rfl, ea⟩ := Sigma.mk.inj (eq_of_heq ea)
  obtain ⟨-, eb⟩ := Sigma.mk.inj eb
  obtain ⟨rfl, eb⟩ := Sigma.mk.inj (eq_of_heq eb)
  obtain ⟨-, ec⟩ := Sigma.mk.inj ec
  obtain ⟨-, ec⟩ := Sigma.mk.inj (eq_of_heq ec)
  obtain rfl := eq_of_heq ea
  obtain rfl := eq_of_heq eb
  obtain rfl := eq_of_heq ec
  exact composite_eq hZ hc

/-- A morphism is an isomorphism exactly when its arrow is invertible. -/
theorem isIso_iff {p q : HoPoint hZ} (f : p ⟶ q) : IsIso f ↔ (arrow f).IsIso := by
  refine ⟨fun _ => ⟨⟨arrow (inv f), ?_⟩, ⟨arrow (inv f), ?_⟩⟩, ?_⟩
  · exact (isComposite_arrow_iff f (inv f) (𝟙 p)).2 (IsIso.hom_inv_id f)
  · exact (isComposite_arrow_iff (inv f) f (𝟙 q)).2 (IsIso.inv_hom_id f)
  · rintro ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩
    obtain ⟨g, rfl⟩ := exists_arrow_eq (hZ := hZ) v (p := q) (q := p) hv.endpoints.1.symm
      hv.endpoints.2.2.symm
    obtain ⟨g', rfl⟩ := exists_arrow_eq (hZ := hZ) v' (p := q) (q := p) hv'.endpoints.2.1.symm
      hv'.endpoints.1
    have h₁ : f ≫ g = 𝟙 p := (isComposite_arrow_iff f g _).1 hv
    have h₂ : g' ≫ f = 𝟙 q := (isComposite_arrow_iff g' f _).1 hv'
    have e : g' = g := by rw [← Category.comp_id g', ← h₁, reassoc_of% h₂]
    exact ⟨g, h₁, e ▸ h₂⟩

section Map

/-- The functor of a map of Segal spaces. -/
noncomputable def map (φ : Z ⟶ Z') : HoPoint hZ ⥤ HoPoint hZ' where
  obj p := ⟨(φ.app (op ⦋0⦌)).app (op ⦋0⦌) p.point⟩
  map {p q} f := SSet.mapπ₀ (mapSpace.map φ p.point q.point) f
  map_id p := arrow_injective (HoArrow.map_id_arrow φ p.point)
  map_comp f g := (composite_eq hZ' ((isComposite_composite hZ f g).map φ)).symm

/-- The arrow of the image of a morphism is the image of its arrow. -/
theorem arrow_map (φ : Z ⟶ Z') {p q : HoPoint hZ} (f : p ⟶ q) :
    arrow ((map (hZ' := hZ') φ).map f) = (arrow f).map φ := rfl

/-- The point of the image of an object. -/
theorem point_map_obj (φ : Z ⟶ Z') (p : HoPoint hZ) :
    ((map (hZ' := hZ') φ).obj p).point = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) p.point := rfl

/-- Two functors into the homotopy category agree when they agree on points and arrows. -/
theorem functor_ext {C : Type*} [Category C] {F G : C ⥤ HoPoint hZ}
    (hobj : ∀ p, F.obj p = G.obj p)
    (hmap : ∀ {p q : C} (f : p ⟶ q), arrow (F.map f) = arrow (G.map f)) : F = G := by
  have key : ∀ {a b a' b' : HoPoint hZ} (s : a ⟶ b) (t : a' ⟶ b'), a = a' → b = b' →
      arrow s = arrow t → HEq s t := by
    rintro a b a' b' s t rfl rfl h
    exact heq_of_eq (arrow_injective h)
  exact Functor.hext hobj fun p q f => key _ _ (hobj p) (hobj q) (hmap f)

/-- The identity map fixes every arrow. -/
theorem map_id_arrow_eq (u : HoArrow Z) : u.map (𝟙 Z) = u := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  refine congrArg (fun a => (⟨x, y, a⟩ : HoArrow Z)) ((SSet.mapπ₀_mk _ _).trans ?_)
  refine congrArg SSet.π₀.mk ?_
  have h : mapSpace.map (𝟙 Z) x y = 𝟙 (mapSpace Z x y) := by
    refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [mapSpace.map] <;> rfl
  exact congrArg (fun k => k.app (op ⦋0⦌) p) h

/-- The functor of an identity map is the identity. -/
theorem map_id : map (hZ := hZ) (hZ' := hZ) (𝟙 Z) = 𝟭 (HoPoint hZ) :=
  functor_ext (fun _ => rfl) fun f => (arrow_map (𝟙 Z) f).trans (map_id_arrow_eq (arrow f))

/-- The functor of a composite of maps is the composite of the functors. -/
theorem map_comp (φ : Z ⟶ Z') (ψ : Z' ⟶ Z'') :
    map (hZ := hZ) (hZ' := hZ'') (φ ≫ ψ) = map (hZ' := hZ') φ ⋙ map ψ :=
  functor_ext (fun _ => rfl) fun f => (HoArrow.map_map φ ψ (arrow f)).symm

end Map

section Paths

/-- Points of level `0` in one path component are isomorphic. -/
theorem nonempty_iso_of_π₀_eq {p q : HoPoint hZ}
    (h : SSet.π₀.mk p.point = SSet.π₀.mk q.point) : Nonempty (p ≅ q) := by
  have := hZ.1 0
  have := hZ.1 1
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨f, g, t, t', t₁, t₂, t₃, t₁', t₂', ⟨e'⟩⟩ := exists_inverse_arrows_of_edge Z e
  exact ⟨
    { hom := SSet.π₀.mk f
      inv := SSet.π₀.mk g
      hom_inv_id := composite_eq hZ ⟨t, congrArg _ t₁, congrArg _ t₂, congrArg _ t₃⟩
      inv_hom_id := composite_eq hZ ⟨t', congrArg _ t₁', congrArg _ t₂', SSet.π₀.sound e'⟩ }⟩

end Paths

end HoPoint

end HigherCat
