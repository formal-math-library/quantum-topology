/-
The slices of the Γ-object of composite algebras in rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence

/-!
# Restrictions of the spaces of composite algebras in rows

All maps into the powers of the rows are functorial in triples of a shape, a multi-index of the
rows and a length of chains.  A restriction of a `Γ`-object of composite algebras along a family
of multi-indices is therefore recognised from the chains of algebras of the rows at the triples
of this family.

## Main definitions and results

* `HigherCat.Bridge.tripleMap`, `HigherCat.Bridge.chainsIncl`
* `HigherCat.Bridge.image_range_chainsIncl_tripleMap_le`
* `HigherCat.Bridge.nonempty_restriction_iso`
-/

universe u v w

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {n m : ℕ}

/-- All chains of maps of shape `I` into the simplicial set containing a power of a row. -/
noncomputable abbrev levelAmbient (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) (j : SimplexCategory) : SSet.{u} :=
  (ihom (SSet.stdSimplex.{u}.obj j)).obj ((ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l))

variable (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (k : SegalGamma)

/-- The map on maps of given shapes induced by maps of shapes and of rows. -/
noncomputable abbrev shapeMap {I I' : Fin n → SimplexCategory} {l l' : Fin m → SimplexCategory}
    (g : I ⟶ I') (w : l ⟶ l') :
    (ihom (NDelta.over.{u} I')).obj (rowBase 𝒱 n k l') ⟶
      (ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l) :=
  (ihom (NDelta.over.{u} I')).map
      ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n) ≫
    (MonoidalClosed.pre
      (show NDelta.over.{u} I ⟶ NDelta.over.{u} I' from (NDelta.overFunctor.{u} n).map g)).app _

/-- The map on all chains induced by maps of shapes, of rows and of lengths. -/
noncomputable def tripleMap {I I' : Fin n → SimplexCategory} {l l' : Fin m → SimplexCategory}
    {j j' : SimplexCategory} (g : I ⟶ I') (w : l ⟶ l') (θ : j ⟶ j') :
    levelAmbient 𝒱 k I' l' j' ⟶ levelAmbient 𝒱 k I l j :=
  (ihom (SSet.stdSimplex.{u}.obj j')).map (shapeMap 𝒱 k g w) ≫
    (MonoidalClosed.pre (SSet.stdSimplex.{u}.map θ)).app _

/-- Identities act trivially on shapes. -/
theorem shapeMap_id (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    shapeMap 𝒱 k (𝟙 I) (𝟙 l) = 𝟙 _ := by
  rw [shapeMap, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_whiskerRight, CategoryTheory.Functor.map_id, Category.id_comp]
  refine Eq.trans (congrArg
    (fun F : NDelta.over.{u} I ⟶ NDelta.over.{u} I => (MonoidalClosed.pre F).app _)
    (show _ = 𝟙 _ from (NDelta.overFunctor.{u} n).map_id I)) ?_
  rw [MonoidalClosed.pre_id]
  rfl

/-- With no change of shape and row only the chains are restricted. -/
theorem tripleMap_id_id (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    {j j' : SimplexCategory} (θ : j ⟶ j') :
    tripleMap 𝒱 k (𝟙 I) (𝟙 l) θ = (MonoidalClosed.pre (SSet.stdSimplex.{u}.map θ)).app _ := by
  rw [tripleMap, shapeMap_id, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- Identities act trivially on all chains. -/
theorem tripleMap_id (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    (j : SimplexCategory) : tripleMap 𝒱 k (𝟙 I) (𝟙 l) (𝟙 j) = 𝟙 _ := by
  rw [tripleMap_id_id]
  refine (congrArg (fun F : SSet.stdSimplex.{u}.obj j ⟶ SSet.stdSimplex.{u}.obj j =>
    (MonoidalClosed.pre F).app _) (show _ = 𝟙 _ from SSet.stdSimplex.{u}.map_id j)).trans ?_
  rw [MonoidalClosed.pre_id]
  rfl

variable {I I' I'' : Fin n → SimplexCategory} {l l' l'' : Fin m → SimplexCategory}
  {j j' j'' : SimplexCategory}

/-- The maps on maps of given shapes compose. -/
theorem shapeMap_comp (g : I ⟶ I') (g' : I' ⟶ I'') (w : l ⟶ l') (w' : l' ⟶ l'') :
    shapeMap 𝒱 k g' w' ≫ shapeMap 𝒱 k g w = shapeMap 𝒱 k (g ≫ g') (w ≫ w') := by
  let ψ := fun {a b : Fin m → SimplexCategory} (w : a ⟶ b) =>
    (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n
  have hψ : ψ w' ≫ ψ w = ψ (w ≫ w') := by
    simp only [ψ, op_comp, CategoryTheory.Functor.map_comp, MonoidalCategory.comp_whiskerRight]
  let F : ∀ {a b : Fin n → SimplexCategory}, (a ⟶ b) → (NDelta.over.{u} a ⟶ NDelta.over.{u} b) :=
    fun g => (NDelta.overFunctor.{u} n).map g
  have hF : F g ≫ F g' = F (g ≫ g') := ((NDelta.overFunctor.{u} n).map_comp g g').symm
  show ((ihom _).map (ψ w') ≫ (MonoidalClosed.pre (F g')).app _) ≫
      (ihom _).map (ψ w) ≫ (MonoidalClosed.pre (F g)).app _ =
    (ihom _).map (ψ (w ≫ w')) ≫ (MonoidalClosed.pre (F (g ≫ g'))).app _
  rw [← hψ, ← hF, CategoryTheory.Functor.map_comp, MonoidalClosed.pre_map, NatTrans.comp_app,
    Category.assoc, Category.assoc, ← (MonoidalClosed.pre (F g')).naturality_assoc (ψ w)]

/-- The maps on all chains compose. -/
theorem tripleMap_comp (g : I ⟶ I') (g' : I' ⟶ I'') (w : l ⟶ l') (w' : l' ⟶ l'') (θ : j ⟶ j')
    (θ' : j' ⟶ j'') :
    tripleMap 𝒱 k g' w' θ' ≫ tripleMap 𝒱 k g w θ =
      tripleMap 𝒱 k (g ≫ g') (w ≫ w') (θ ≫ θ') := by
  rw [tripleMap, tripleMap, tripleMap, ← shapeMap_comp 𝒱 k g g' w w',
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp SSet.stdSimplex,
    MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc, Category.assoc,
    ← (MonoidalClosed.pre (SSet.stdSimplex.{u}.map θ')).naturality_assoc]
  simp only [shapeMap, CategoryTheory.Functor.map_comp, Category.assoc]

/-- The maps of the `Γ`-object of all maps at a fixed object of `Γ`. -/
theorem rowsAmbient_map_eq_tripleMap {K K' : Fin (n + 1 + m) → SimplexCategory} (f : K ⟶ K') :
    ((rowsAmbient 𝒱 n).obj k).map f.op =
      tripleMap 𝒱 k ((initFunctor n).map ((takeFunctor (n + 1) m).map f))
        ((dropFunctor (n + 1) m).map f) ((takeFunctor (n + 1) m).map f (Fin.last n)) := by
  rw [rowsAmbient_obj_map]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((ihom _).map_comp _ _).symm)

variable {𝒱} (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})

/-- The chains of algebras of a row among all chains. -/
noncomputable abbrev chainsIncl (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    (j : SimplexCategory) :
    (core ((ihom (SSet.stdSimplex.{u}.obj j)).obj (rowAlg π n k I l : SSet.{u})) : SSet.{u}) ⟶
      levelAmbient 𝒱 k I l j :=
  ((core _).ι ≫ (ihom _).map (rowAlg π n k I l).ι) ≫
    (ihom (SSet.stdSimplex.{u}.obj j)).map (rowIncl π n k I l)

/-- The chains of algebras of a row inject among all chains. -/
theorem mono_chainsIncl (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    (j : SimplexCategory) : Mono (chainsIncl k π I l j) :=
  @mono_comp _ _ _ _ _ _ (mono_comp _ _) _ (inferInstanceAs
    (Mono ((ihom (SSet.stdSimplex.{u}.obj j)).map (rowIncl π n k I l))))

/-- The chains of algebras of a row are chains in their image among all maps. -/
theorem range_chainsIncl :
    Subcomplex.range (chainsIncl k π I l j) = Subcomplex.range
      ((core ((ihom (SSet.stdSimplex.{u}.obj j)).obj (rowImage π n k I l : SSet.{u}))).ι ≫
        (ihom _).map (rowImage π n k I l).ι) :=
  (Subcomplex.range_comp _ _).trans (range_core_image _ _)

variable {π} {k}

section

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hn : 1 ≤ n)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)

include hπ hdeg hn hgood

/-- The maps on all chains keep the chains of algebras. -/
theorem image_range_chainsIncl_tripleMap_le (g : I ⟶ I') (w : l ⟶ l') (θ : j ⟶ j') :
    (Subcomplex.range (chainsIncl k π I' l' j')).image (tripleMap 𝒱 k g w θ) ≤
      Subcomplex.range (chainsIncl k π I l j) := by
  rw [range_chainsIncl, range_chainsIncl]
  refine image_range_core_ihom_le ((Subcomplex.image_comp _ _ _).le.trans ?_) _
  exact (Subcomplex.image_monotone _ (image_rowImage_row_le hπ hdeg k _ w)).trans
    (image_rowImage_restrict_le hπ hdeg hn hgood k g l)

/-- Identifications of shapes, rows and lengths identify the chains of algebras. -/
theorem image_range_chainsIncl_tripleMap_eq (g : I ≅ I') (w : l ≅ l') (θ : j ≅ j') :
    (Subcomplex.range (chainsIncl k π I' l' j')).image (tripleMap 𝒱 k g.hom w.hom θ.hom) =
      Subcomplex.range (chainsIncl k π I l j) := by
  refine le_antisymm (image_range_chainsIncl_tripleMap_le hπ hdeg hn hgood _ _ _) ?_
  conv_lhs => rw [← Category.comp_id (chainsIncl k π I l j), ← tripleMap_id 𝒱 k I l j,
    ← g.hom_inv_id, ← w.hom_inv_id, ← θ.hom_inv_id, ← tripleMap_comp, Subcomplex.range_comp,
    Subcomplex.image_comp]
  exact Subcomplex.image_monotone _ (image_range_chainsIncl_tripleMap_le hπ hdeg hn hgood _ _ _)

/-- A restriction of a `Γ`-object of composite algebras is any family which embeds in all chains
onto the chains of algebras of the same triples. -/
theorem nonempty_restriction_iso {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hY : IsAlgRows π n Y) (k : SegalGamma) {C : Type v} [Category.{w} C]
    (s : C ⥤ (Fin (n + 1 + m) → SimplexCategory)) {I : C ⥤ (Fin n → SimplexCategory)}
    {l : C ⥤ (Fin m → SimplexCategory)} {j : C ⥤ SimplexCategory}
    (α : I ≅ s ⋙ takeFunctor (n + 1) m ⋙ initFunctor n) (β : l ≅ s ⋙ dropFunctor (n + 1) m)
    (γ : j ≅ s ⋙ takeFunctor (n + 1) m ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.last n))
    (T : Cᵒᵖ ⥤ SSet.{u}) (e : ∀ c, T.obj (op c) ⟶ levelAmbient 𝒱 k (I.obj c) (l.obj c) (j.obj c))
    (hm : ∀ c, Mono (e c))
    (hr : ∀ c, Subcomplex.range (e c) =
      Subcomplex.range (chainsIncl k π (I.obj c) (l.obj c) (j.obj c)))
    (hnat : ∀ {c c' : C} (f : c ⟶ c'),
      T.map f.op ≫ e c = e c' ≫ tripleMap 𝒱 k (I.map f) (l.map f) (j.map f)) :
    Nonempty (s.op ⋙ Y.obj k ≅ T) := by
  obtain ⟨ι, hι⟩ := hY
  let δ : ∀ c, levelAmbient 𝒱 k _ _ _ ⟶ levelAmbient 𝒱 k (I.obj c) (l.obj c) (j.obj c) :=
    fun c => tripleMap 𝒱 k (α.hom.app c) (β.hom.app c) (γ.hom.app c)
  let χ : ∀ c, (Y.obj k).obj (op (s.obj c)) ⟶ levelAmbient 𝒱 k (I.obj c) (l.obj c) (j.obj c) :=
    fun c => (ι.app k).app (op (s.obj c)) ≫ δ c
  have hχm : ∀ c, Mono (χ c) := fun c => by
    have : IsIso (δ c) := ⟨tripleMap 𝒱 k (α.inv.app c) (β.inv.app c) (γ.inv.app c),
      by rw [tripleMap_comp, Iso.inv_hom_id_app, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
         exact tripleMap_id 𝒱 k _ _ _,
      by rw [tripleMap_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
         exact tripleMap_id 𝒱 k _ _ _⟩
    exact @mono_comp _ _ _ _ _ _ (hι k _).1 (δ c) (show Mono (δ c) from inferInstance)
  have hχr : ∀ c, Subcomplex.range (χ c) = Subcomplex.range (e c) := fun c => by
    rw [hr]
    refine (Subcomplex.range_comp _ _).trans ((congrArg (Subcomplex.image · (δ c))
      ((hι k _).2.trans ?_)).trans
        (image_range_chainsIncl_tripleMap_eq hπ hdeg hn hgood (α.app c) (β.app c) (γ.app c)))
    exact (Subcomplex.range_comp _ _).symm
  choose φ hφ using fun c => @InfinityCat.exists_iso_comp_eq_of_range_eq _ _ _ (χ c) (e c)
    (hχm c) (hm c) (hχr c)
  refine ⟨NatIso.ofComponents (fun c => φ c.unop) fun {c c'} f => ?_⟩
  have := hm c'.unop
  refine (cancel_mono (e c'.unop)).1 ?_
  rw [Category.assoc, Category.assoc, hφ, show T.map f ≫ e c'.unop = _ from hnat f.unop,
    reassoc_of% (hφ c.unop)]
  show (Y.obj k).map (s.map f.unop).op ≫ (ι.app k).app _ ≫ δ c'.unop = _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ δ c'.unop)
    ((ι.app k).naturality (s.map f.unop).op)).trans ((Category.assoc _ _ _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg ((ι.app k).app _ ≫ ·) ?_
  refine (congrArg (· ≫ δ c'.unop) (rowsAmbient_map_eq_tripleMap 𝒱 k (s.map f.unop))).trans ?_
  refine (tripleMap_comp 𝒱 k _ _ _ _ _ _).trans (Eq.trans ?_ (tripleMap_comp 𝒱 k _ _ _ _ _ _).symm)
  congr 1
  · exact (α.hom.naturality f.unop).symm
  · exact (β.hom.naturality f.unop).symm
  · exact (γ.hom.naturality f.unop).symm

end

end HigherCat.Bridge
