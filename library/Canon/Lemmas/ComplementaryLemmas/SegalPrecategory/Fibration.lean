import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.Isofibration

/-!
# The levelwise discrete nerve of an isofibration

* `hasLiftingProperty_of_isIsofibration`: for an isofibration `p : C ⥤ D` of small categories the
  map of levelwise discrete nerves has the right lifting property against every map of Segal
  precategories that is injective on objects and induces coherent equivalences of the simplicial
  sets of maps to levelwise discrete nerves.

The lift is found up to a natural isomorphism, which is then corrected twice: over `C` and over `D`.
Both corrections are lifts against fully faithful functors that are surjective on objects, from
categories of objects with an isomorphism (`IsoComma`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
  Opposite SSet.DiscreteBisimplicial SimplicialObject
open SSet.Truncated.HomotopyCategory (mk homMk)

namespace ComplementaryLemmas.SegalPrecategory

section IsoComma

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (p : C ⥤ D)

/-- The category of the objects of `C` with an isomorphism from their image in `D`. -/
abbrev IsoComma : Type (max u₁ u₂ v₂) :=
  InducedCategory C fun x : Σ (c : C) (d : D), p.obj c ≅ d ↦ x.1

/-- The object of `C`. -/
abbrev IsoComma.src : IsoComma p ⥤ C := inducedFunctor _

/-- The target of the isomorphism. -/
@[simps]
def IsoComma.tgt : IsoComma p ⥤ D where
  obj x := x.2.1
  map {x y} f := x.2.2.inv ≫ p.map f.hom ≫ y.2.2.hom

variable {p}

/-- A functor to `IsoComma p` whose isomorphisms are those of `v : T ⋙ p ≅ T'` has target `T'`. -/
theorem IsoComma.comp_tgt_eq {J : Type u₃} [Category.{v₃} J] {V : J ⥤ IsoComma p} {T : J ⥤ C}
    {T' : J ⥤ D} (v : T ⋙ p ≅ T') (hV : V ⋙ src p = T)
    (hobj : ∀ j, V.obj j = ⟨T.obj j, T'.obj j, v.app j⟩) : V ⋙ tgt p = T' := by
  let V₀ : J ⥤ IsoComma p :=
    { obj j := ⟨T.obj j, T'.obj j, v.app j⟩
      map f := InducedCategory.homMk (T.map f) }
  have h : V = V₀ := functor_ext_of_comp_eq (F := src p) hV hobj
  rw [h]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun j k f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (v.inv.app j ≫ ·) (v.hom.naturality f)).trans (v.inv_hom_id_app_assoc j _)

end IsoComma

section Glue

variable {C D : Type} [SmallCategory C] [SmallCategory D] {p : C ⥤ D}
  {X : SimplicialObject SSet.{0}} {S : Type}
  (e : X.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj S)

/-- Composition with a functor, on the row of vertices. -/
theorem toCat_rowMap_comp (h : X ⟶ discreteSimplicial (nerve C)) (F : C ⥤ D) :
    toCat (rowMap (h ≫ discreteNerveMap F)) = toCat (rowMap h) ⋙ F :=
  toCat_comp (rowMap h) F

/-- An object is the one that its vertex names. -/
theorem inv_vertex (k : (row0.obj X) _⦋0⦌) :
    e.inv.app (op ⦋0⦌) (vertex e (m := op ⦋0⦌) (l := op ⦋0⦌) k 0) = k := by
  have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine (hom_inv e _).trans ?_
  exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) k) ((congrArg X.map h).trans (X.map_id _))

/-- The objects of a map to the levelwise discrete nerve of the category of isomorphisms. -/
def isoObjects (F : X ⟶ discreteSimplicial (nerve C)) (g : X ⟶ discreteSimplicial (nerve D))
    (v : toCat (rowMap F) ⋙ p ≅ toCat (rowMap g)) (k : (row0.obj X) _⦋0⦌) : IsoComma p :=
  ⟨(toCat (rowMap F)).obj (mk k), (toCat (rowMap g)).obj (mk k), v.app (mk k)⟩

/-- A natural isomorphism as a map to the levelwise discrete nerve of the category of
isomorphisms. -/
noncomputable def isoMap (F : X ⟶ discreteSimplicial (nerve C))
    (g : X ⟶ discreteSimplicial (nerve D)) (v : toCat (rowMap F) ⋙ p ≅ toCat (rowMap g)) :
    X ⟶ discreteSimplicial (nerve (IsoComma p)) :=
  liftMap e (IsoComma.src p) F (fun s ↦ isoObjects F g v (e.inv.app (op ⦋0⦌) s)) fun _ ↦ rfl

variable (F : X ⟶ discreteSimplicial (nerve C)) (g : X ⟶ discreteSimplicial (nerve D))
  (v : toCat (rowMap F) ⋙ p ≅ toCat (rowMap g))

/-- The source of the map given by a natural isomorphism. -/
theorem isoMap_src : isoMap e F g v ≫ discreteNerveMap (IsoComma.src p) = F :=
  liftMap_comp _ _ _ _ _

/-- The map given by a natural isomorphism, on objects. -/
theorem isoMap_obj (k : (row0.obj X) _⦋0⦌) :
    (toCat (rowMap (isoMap e F g v))).obj (mk k) = isoObjects F g v k := by
  have h : (toCat (rowMap (isoMap e F g v))).obj (mk k) = isoObjects F g v
    (e.inv.app (op ⦋0⦌) (vertex e (m := op ⦋0⦌) (l := op ⦋0⦌) k 0)) := rfl
  rw [h, inv_vertex]

/-- The target of the map given by a natural isomorphism. -/
theorem isoMap_tgt : isoMap e F g v ≫ discreteNerveMap (IsoComma.tgt p) = g := by
  have h1 : toCat (rowMap (isoMap e F g v)) ⋙ IsoComma.src p = toCat (rowMap F) := by
    rw [← toCat_rowMap_comp, isoMap_src]
  have h2 : ∀ j, (toCat (rowMap (isoMap e F g v))).obj j =
      ⟨(toCat (rowMap F)).obj j, (toCat (rowMap g)).obj j, v.app j⟩ := by
    intro j
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective j
    exact isoMap_obj e F g v k
  have h3 := IsoComma.comp_tgt_eq v h1 h2
  exact rowMap_injective (toCat_injective ((toCat_rowMap_comp _ _).trans h3))

end Glue

section Isofibration

variable {C D : Type} [SmallCategory C] [SmallCategory D] (p : C ⥤ D)

/-- An object with its identity. -/
@[simps]
def reflFunctor : C ⥤ IsoComma (𝟭 C) where
  obj c := ⟨c, c, Iso.refl _⟩
  map f := InducedCategory.homMk f

/-- The image of an isomorphism under a functor. -/
@[simps]
def mapFunctor : IsoComma (𝟭 C) ⥤ IsoComma p where
  obj x := ⟨x.1, p.obj x.2.1, p.mapIso x.2.2⟩
  map f := InducedCategory.homMk f.hom

instance : (mapFunctor p).Full where
  map_surjective f := ⟨InducedCategory.homMk f.hom, rfl⟩

instance : (mapFunctor p).Faithful where
  map_injective {x y _ _} h := InducedCategory.hom_ext
    (congrArg (fun φ : (mapFunctor p).obj x ⟶ (mapFunctor p).obj y ↦ φ.hom) h)

/-- Isofibrations are the functors for which every isomorphism from an image lifts. -/
theorem mapFunctor_surjective (hp : p.IsIsofibration) : Function.Surjective (mapFunctor p).obj := by
  rintro ⟨c, d, θ⟩
  obtain ⟨c', u, h, hu⟩ := hp c d θ
  subst h
  refine ⟨⟨c, c', u⟩, ?_⟩
  have : p.mapIso u = θ := Iso.ext (by simpa using hu)
  simp only [mapFunctor, ← this]

theorem mapFunctor_comp_tgt : mapFunctor p ⋙ IsoComma.tgt p = IsoComma.tgt (𝟭 C) ⋙ p :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change p.map x.2.2.inv ≫ p.map f.hom ≫ p.map y.2.2.hom = p.map (x.2.2.inv ≫ f.hom ≫ y.2.2.hom)
    simp only [Functor.map_comp]

theorem reflFunctor_comp_tgt : reflFunctor ⋙ IsoComma.tgt (𝟭 C) = 𝟭 C :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (Category.id_comp _).trans (Category.comp_id _)

end Isofibration

section Lifting

variable {C D : Type} [SmallCategory C] [SmallCategory D]

theorem discreteNerveMap_comp {E : Type} [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E) :
    discreteNerveMap F ≫ discreteNerveMap G = discreteNerveMap (F ⋙ G) :=
  rfl

theorem discreteNerveMap_id : discreteNerveMap (𝟭 C) = 𝟙 _ :=
  rfl

/-- An object of `IsoComma p` whose isomorphism is an identity comes from an object of `C`. -/
theorem isoComma_eq {p : C ⥤ D} {c c' : C} {d : D} (θ : p.obj c ≅ d) (hc : c' = c) (e : p.obj c = d)
    (hθ : θ.hom = eqToHom e) : (mapFunctor p).obj (reflFunctor.obj c') = ⟨c, d, θ⟩ := by
  subst hc e
  obtain rfl : θ = p.mapIso (Iso.refl _) := Iso.ext (hθ.trans (p.map_id _).symm)
  rfl

variable {A B : SimplicialObject SSet.{0}} {SA SB : Type}
    (eA : A.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj SA)
    (eB : B.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj SB)

include eA eB in
/-- A map of simplicial spaces with discrete spaces of objects that is injective on objects and
induces equivalences of the categories of maps to nerves has the left lifting property against the
levelwise discrete nerve of every isofibration. -/
theorem hasLiftingProperty_of_isIsofibration (i : A ⟶ B)
    (hinj : Function.Injective ((i.app (op ⦋0⦌)).app (op ⦋0⦌)))
    (hi : ∀ (C : Type) [SmallCategory C],
      IsCoherentEquivalence (eHomWhiskerRight SSet i (discreteSimplicial (nerve C))))
    (p : C ⥤ D) (hp : p.IsIsofibration) : HasLiftingProperty i (discreteNerveMap p) := by
  refine ⟨fun {t g} sq ↦ ?_⟩
  obtain ⟨b, ⟨u⟩⟩ := exists_extension i (hi C) t
  have sq1 : CommSq (isoMap (p := 𝟭 C) eA (i ≫ b) t u) i
    (discreteNerveMap (IsoComma.src (𝟭 C))) b := ⟨isoMap_src _ _ _ _⟩
  have := hasLiftingProperty_of_fullyFaithful eA eB i hinj (IsoComma.src (𝟭 C))
    fun c ↦ ⟨⟨c, c, Iso.refl _⟩, rfl⟩
  let F := sq1.lift ≫ discreteNerveMap (IsoComma.tgt (𝟭 C))
  have hF : i ≫ F = t := by
    rw [← Category.assoc, sq1.fac_left, isoMap_tgt]
  obtain ⟨v, hv⟩ := exists_iso i (hi D) (F ≫ discreteNerveMap p) g
    (by rw [← Category.assoc, hF, sq.w])
  let v' : toCat (rowMap F) ⋙ p ≅ toCat (rowMap g) := eqToIso (toCat_rowMap_comp F p).symm ≪≫ v
  have hv' : ∀ a, ∃ e, v'.hom.app (mk ((row0.map i).app _ a)) = eqToHom e := by
    intro a
    obtain ⟨e, he⟩ := hv a
    refine ⟨(Functor.congr_obj (toCat_rowMap_comp F p).symm _).trans e, ?_⟩
    simp only [v', Iso.trans_hom, NatTrans.comp_app, he, eqToIso.hom, eqToHom_app, eqToHom_trans]
  have sq2 : CommSq (t ≫ discreteNerveMap reflFunctor) i (discreteNerveMap (mapFunctor p))
      (isoMap eB F g v') := ⟨by
    refine hom_ext_of_faithful eA (IsoComma.src p) ?_ fun a ↦ ?_
    · rw [Category.assoc i, isoMap_src, hF]
      rfl
    · have h1 : onObjects eB (isoMap eB F g v') (mapObjects eA eB i a) =
          isoObjects F g v' ((row0.map i).app (op ⦋0⦌) (eA.inv.app (op ⦋0⦌) a)) :=
        (onObjects_liftMap eB _ _ _ _ _).trans (congrArg (isoObjects F g v') (hom_inv eB _))
      rw [onObjects_comp eA eB, h1]
      obtain ⟨e, he⟩ := hv' (eA.inv.app (op ⦋0⦌) a)
      exact isoComma_eq _ (congrArg (fun φ ↦ onObjects eA φ a) hF.symm) e he⟩
  have := hasLiftingProperty_of_fullyFaithful eA eB i hinj (mapFunctor p)
    (mapFunctor_surjective p hp)
  refine ⟨⟨{ l := sq2.lift ≫ discreteNerveMap (IsoComma.tgt (𝟭 C)), fac_left := ?_,
             fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, sq2.fac_left, Category.assoc, discreteNerveMap_comp, reflFunctor_comp_tgt,
      discreteNerveMap_id, Category.comp_id]
  · rw [Category.assoc, discreteNerveMap_comp, ← mapFunctor_comp_tgt, ← discreteNerveMap_comp,
      ← Category.assoc, sq2.fac_right, isoMap_tgt]

end Lifting

end ComplementaryLemmas.SegalPrecategory
