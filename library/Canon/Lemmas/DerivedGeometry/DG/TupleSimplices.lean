import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearComp

/-!
# Simplices of maps of tuples of semifree modules

A `d`-simplex of maps from one tuple of semifree modules to another is determined by its algebra
part and by one morphism of the operator category, the one at the simplex `d` itself, and every
morphism there with the given algebra map occurs.

## Main results

* `DerivedGeometry.levelMap_comp_maps`, `DerivedGeometry.comp_levelMap_maps`: composites with
  the restrictions along maps of simplices.
* `DerivedGeometry.SemifreeTuple.hom_ext_gen`: a morphism out of a level is known on generators.
* `DerivedGeometry.tupleSimplex_ext`, `DerivedGeometry.exists_tupleSimplex`.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Composites regrouped along a map that keeps the order of the positions have no sign. -/
lemma Koszul.crossing_id_eq_zero {p : ℕ} (S : Finset (Fin p)) (d : Fin p → ℤ) :
    crossing (fun a : Fin p => some a) S d = 0 :=
  crossing_eq_zero d fun a _ b _ ⟨hab, i, i', hi, hi', h⟩ => by
    obtain rfl := Option.some_injective _ hi
    obtain rfl := Option.some_injective _ hi'
    exact lt_asymm hab h

namespace SemifreeTuple

variable (X : SemifreeTuple k) {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n')

/-- The restriction of the modules of one position along a map of simplices. -/
noncomputable def restrict (a : Fin X.index.card) :
    ((X.level n).obj a).carrier →+ ((X.level n').obj a).carrier :=
  (X.obj a).baseChangeMap ((constIncl X.alg.1).app n).hom ((constIncl X.alg.1).app n').hom
    ((tensorForms X.alg.1).map f).hom

/-- Restriction preserves degrees. -/
lemma restrict_mem (a : Fin X.index.card) {m : ℤ} {u : ((X.level n).obj a).carrier}
    (hu : u ∈ ((X.level n).obj a).deg m) : X.restrict f a u ∈ ((X.level n').obj a).deg m :=
  SemifreeModule.baseChangeMap_mem _ _ hu

/-- Restriction is semilinear. -/
lemma restrict_smul (a : Fin X.index.card) (r : (X.level n).alg.obj.carrier)
    (u : ((X.level n).obj a).carrier) :
    X.restrict f a (r • u) = (X.levelMap f).algHom.hom.toAlgHom r • X.restrict f a u :=
  SemifreeModule.baseChangeMap_smul _ _ r u

/-- Restriction commutes with the differentials. -/
lemma restrict_d (a : Fin X.index.card) (u : ((X.level n).obj a).carrier) :
    X.restrict f a (((X.level n).obj a).d u) = ((X.level n').obj a).d (X.restrict f a u) :=
  SemifreeModule.baseChangeMap_d _ _ (X.constIncl_comp f) u

/-- Restriction along a map of simplices applied to a tuple of homogeneous elements. -/
noncomputable abbrev restrictTuple (x : ∀ a, ((X.level n).obj a).Homog) :
    ∀ a, ((X.level n').obj a).Homog :=
  mapTuple (M := (X.level n').obj) (M' := (X.level n).obj) (X.restrict f)
    (fun a => X.restrict_mem f a) x

/-- The modules at one level, as semifree modules. -/
noncomputable abbrev levelModule (n : SimplexCategoryᵒᵖ) (a : Fin X.index.card) :
    SemifreeModule (X.level n).alg.obj :=
  (X.obj a).baseChange ((constIncl X.alg.1).app n).hom

/-- Restriction sends tuples of generators to tuples of generators. -/
lemma mapTuple_restrict_genTuple {S : Finset (Fin X.index.card)}
    (i : Gens (X.levelModule n) S) :
    X.restrictTuple f (genTuple i) =
      genTuple (M := X.levelModule n') (S := S) i := by
  funext a
  by_cases h : a ∈ S
  · rw [genTuple_of_mem (M := X.levelModule n') i h]
    refine DGModule.Homog.ext ?_ ?_
    · change (genTuple i a).degree = _
      rw [genTuple_of_mem i h]
      rfl
    change X.restrict f a (genTuple i a).val = _
    rw [genTuple_of_mem i h]
    change Finsupp.mapRange.addMonoidHom
        ((tensorForms X.alg.1).map f).hom.toAlgHom.toRingHom.toAddMonoidHom
        (Finsupp.single (i ⟨a, h⟩) 1) = Finsupp.single (i ⟨a, h⟩) 1
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    exact congrArg _ (map_one ((tensorForms X.alg.1).map f).hom.toAlgHom)
  · rw [genTuple_of_notMem (M := X.levelModule n') i h]
    refine DGModule.Homog.ext ?_ ?_
    · change (genTuple i a).degree = 0
      rw [genTuple_of_notMem i h]
    · change X.restrict f a (genTuple i a).val = 0
      rw [genTuple_of_notMem i h]
      exact _root_.map_zero (X.restrict f a)

/-- Morphisms out of a level with the same algebra map and the same map of positions that agree
on tuples of generators are equal. -/
theorem hom_ext_gen {Z : ModuleTuple.{u} k} {F G : X.level n ⟶ Z} (hA : F.algHom = G.algHom)
    (hI : F.indexHom = G.indexHom)
    (h : ∀ (j : Fin Z.index.card) (i : Gens (X.levelModule n) (fibre F.indexHom j)),
      (F.maps j).toFun (genTuple i) = (G.maps j).toFun (genTuple i)) : F = G := by
  refine ModuleTuple.Hom.ext hA hI fun j x => sub_eq_zero.1 ?_
  have hG : IsGradedMultilinear F.algHom.hom (fun a => (X.levelModule n a).toDGModule)
      (fibre F.indexHom j) (Z.obj j) 0 0 (G.maps j).toFun := by
    rw [hA, hI]
    exact (G.maps j).isGradedMultilinear
  exact ((F.maps j).isGradedMultilinear.sub hG).eq_zero (fun i => sub_eq_zero.2 (h j i)) x

end SemifreeTuple

open SemifreeTuple

variable {X Y : SemifreeTuple k} {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n')

/-- A restriction followed by a morphism. -/
lemma levelMap_comp_maps {Z : ModuleTuple.{u} k} (g : X.level n' ⟶ Z) (j : Fin Z.index.card)
    (x : ∀ a, ((X.level n).obj a).Homog) :
    ((X.levelMap f ≫ g).maps j).toFun x =
      (g.maps j).toFun (X.restrictTuple f x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (g.maps j).toFun _ = _
  rw [show crossing (X.levelMap f).indexHom _ _ = 0 from crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  refine (g.maps j).congr' fun a _ => DGModule.Homog.ext ?_ rfl
  change ∑ b ∈ fibre (𝟙 X.index : X.index ⟶ X.index) a, (x b).degree = _
  exact (Finset.sum_congr (ModuleTuple.fibre_id (n := X.index) a) fun _ _ => rfl).trans
    (Finset.sum_singleton (fun b => (x b).degree) a)

/-- A morphism followed by a restriction. -/
lemma comp_levelMap_maps {Z : ModuleTuple.{u} k} (g : Z ⟶ Y.level n) (j : Fin Y.index.card)
    (x : ∀ a, (Z.obj a).Homog) :
    ((g ≫ Y.levelMap f).maps j).toFun x = Y.restrict f j ((g.maps j).toFun x) := by
  change ((crossing _ _ _).negOnePow : ℤ) • Y.restrict f j ((g.maps j).toFun x) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ c, c ∈ fibre (g.indexHom ≫ 𝟙 Y.index : Z.index ⟶ Y.index) j →
      g.indexHom c = some j := fun c hc => by
    have hc' : (g.indexHom c).bind some = some j := mem_fibre.1 hc
    revert hc'
    cases g.indexHom c <;> exact _root_.id
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- A simplex of maps commutes with the restrictions on tuples of generators. -/
lemma restrict_maps_genTuple {d : SimplexCategoryᵒᵖ}
    (F : (SimplicialCategory.sHom X.forms Y.forms).obj d) (θ : d ⟶ n) (j : Fin Y.index.card)
    {S : Finset (Fin X.index.card)} (i : Gens (X.levelModule d) S) :
    ((F.app n θ).maps j).toFun (genTuple (M := X.levelModule n) i) =
      Y.restrict θ j (((F.app d (𝟙 d)).maps j).toFun (genTuple i)) := by
  have h : X.levelMap θ ≫ F.app n (𝟙 d ≫ θ) = F.app d (𝟙 d) ≫ Y.levelMap θ :=
    F.naturality θ (𝟙 d)
  rw [Category.id_comp] at h
  exact (congrArg ((F.app n θ).maps j).toFun (mapTuple_restrict_genTuple X θ i).symm).trans
    ((levelMap_comp_maps θ (F.app n θ) j (genTuple i)).symm.trans
      ((congrArg (fun H : X.level d ⟶ Y.level n => (H.maps j).toFun (genTuple i)) h).trans
        (comp_levelMap_maps θ (F.app d (𝟙 d)) j (genTuple i))))

/-- Two simplices of maps with the same algebra part that are equal at the simplex itself are
equal. -/
theorem tupleSimplex_ext {d : SimplexCategoryᵒᵖ}
    {F G : (SimplicialCategory.sHom X.forms Y.forms).obj d}
    (hA : (algebraPart X Y).app d F = (algebraPart X Y).app d G)
    (h : F.app d (𝟙 d) = G.app d (𝟙 d)) : F = G := by
  refine Functor.functorHom_ext fun n θ => ?_
  have hI : ∀ H : (SimplicialCategory.sHom X.forms Y.forms).obj d,
      (H.app n θ).indexHom = (H.app d (𝟙 d)).indexHom := fun H => by
    have := indexHom_restrict k H (𝟙 d) θ
    rwa [Category.id_comp] at this
  refine X.hom_ext_gen (congrArg (fun H => H.app n θ) hA) ((hI F).trans
    ((congrArg ModuleTuple.Hom.indexHom h).trans (hI G).symm)) fun j i => ?_
  exact (restrict_maps_genTuple F θ j i).trans ((congrArg (fun H : X.level d ⟶ Y.level d =>
    Y.restrict θ j ((H.maps j).toFun (genTuple i))) h).trans (restrict_maps_genTuple G θ j i).symm)

/-- A morphism at the simplex itself with the algebra map of a simplex of maps of algebras
extends to a simplex of maps over it. -/
theorem exists_tupleSimplex {d : SimplexCategoryᵒᵖ}
    (ψ : (SimplicialCategory.sHom (tensorForms X.alg.1) (tensorForms Y.alg.1)).obj d)
    (G : X.level d ⟶ Y.level d) (hG : G.algHom = ψ.app d (𝟙 d)) :
    ∃ F : (SimplicialCategory.sHom X.forms Y.forms).obj d,
      (algebraPart X Y).app d F = ψ ∧ F.app d (𝟙 d) = G := by
  have hψ : ∀ {n : SimplexCategoryᵒᵖ} (θ : d ⟶ n),
      (X.levelMap θ).algHom.hom ≫ (ψ.app n θ).hom =
        G.algHom.hom ≫ ((tensorForms Y.alg.1).map θ).hom := by
    intro n θ
    have h := ψ.naturality θ (𝟙 d)
    rw [hG]
    have h' : (tensorForms X.alg.1).map θ ≫ ψ.app n (𝟙 d ≫ θ) =
        ψ.app d (𝟙 d) ≫ (tensorForms Y.alg.1).map θ := h
    rw [Category.id_comp] at h'
    exact congrArg InducedCategory.Hom.hom h'
  have key : ∀ (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n) (j : Fin Y.index.card),
      ∃ g : MultilinearMap (ψ.app n θ).hom (X.level n).obj (fibre G.indexHom j) ((Y.level n).obj j),
        ∀ i : Gens (X.levelModule n) (fibre G.indexHom j),
          g.toFun (genTuple (M := X.levelModule n) i) =
          Y.restrict θ j ((G.maps j).toFun (genTuple (M := X.levelModule d) i)) := by
    intro n θ j
    refine exists_multilinearMap (ψ.app n θ).hom _ _ _ (fun i => Y.restrict_mem θ j ?_) ?_
    · have h := (G.maps j).mem' (genTuple (M := X.levelModule d) i)
      exact (congrArg (fun z => (G.maps j).toFun (genTuple (M := X.levelModule d) i) ∈
        ((Y.level d).obj j).deg z) (sum_degree_genTuple (M := X.levelModule d) i)).mp h
    intro f hf hfw i
    have hpost : IsGradedMultilinear (G.algHom.hom ≫ ((tensorForms Y.alg.1).map θ).hom)
        (X.level d).obj (fibre G.indexHom j) ((Y.level n).obj j) 0 0
        fun x => Y.restrict θ j ((G.maps j).toFun x) :=
      (G.maps j).isGradedMultilinear.postcomp (Y.restrict θ j) (Y.restrict_mem θ j)
        (Y.restrict_smul θ j)
    have hpre : IsGradedMultilinear ((X.levelMap θ).algHom.hom ≫ (ψ.app n θ).hom)
        (X.level d).obj (fibre G.indexHom j) ((Y.level n).obj j) 0 0
        fun x => f (X.restrictTuple θ x) :=
      hf.precomp (χ := (X.levelMap θ).algHom.hom) (M' := (X.level d).obj)
        (X.restrict (n := d) (n' := n) θ) (fun a => X.restrict_mem (n := d) (n' := n) θ a)
        (X.restrict_smul (n := d) (n' := n) θ)
    rw [hψ θ] at hpre
    have heq : ∀ x, Y.restrict θ j ((G.maps j).toFun x) =
        f (X.restrictTuple θ x) := fun x =>
      sub_eq_zero.1 ((hpost.sub hpre).eq_zero (M := X.levelModule d) (fun i => sub_eq_zero.2
        ((hfw i).symm.trans (congrArg f (mapTuple_restrict_genTuple X θ i).symm))) x)
    rw [← Y.restrict_d θ j]
    refine ((congrArg (Y.restrict θ j) ((G.maps j).d_apply' _)).trans
      (_root_.map_sum (Y.restrict θ j) _ _)).trans (Finset.sum_congr rfl fun a _ => ?_)
    refine (map_zsmul (Y.restrict θ j) _ _).trans ?_
    have hgen := mapTuple_restrict_genTuple X θ i
    refine congrArg₂ (fun (z : ℤ) (v : ((Y.level n).obj j).carrier) => z • v) ?_ ?_
    · exact congrArg (fun e => ((before (fibre G.indexHom j) a e).negOnePow : ℤ))
        (funext fun b => congrArg DGModule.Homog.degree (congrFun hgen b))
    · refine (heq _).trans (congrArg f ((mapTuple_slot _ _ _ a _).trans ?_))
      refine congrArg₂ (fun T z => DGModule.slot T a z) hgen ?_
      refine (DGModule.Homog.ext ?_ ?_).trans
        (congrArg DGModule.Homog.boundary (congrFun hgen a))
      · rfl
      · exact X.restrict_d θ a _
  choose g hg using key
  let app (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n) : X.level n ⟶ Y.level n :=
    ⟨ψ.app n θ, G.indexHom, g n θ⟩
  refine ⟨⟨app, fun {n n'} e θ => ?_⟩, rfl, ?_⟩
  · refine X.hom_ext_gen (ψ.naturality e θ)
      ((Category.id_comp _).trans (Category.comp_id _).symm) fun j => ?_
    have main : ∀ S : Finset (Fin X.index.card), S = fibre G.indexHom j →
        ∀ i : Gens (X.levelModule n) S,
          ((X.levelMap e ≫ app n' (θ ≫ e)).maps j).toFun (genTuple i) =
            ((app n θ ≫ Y.levelMap e).maps j).toFun (genTuple i) := by
      rintro S rfl i
      refine (levelMap_comp_maps e (app n' (θ ≫ e)) j (genTuple i)).trans
        (Eq.trans ?_ (comp_levelMap_maps e (app n θ) j (genTuple i)).symm)
      refine (congrArg ((app n' (θ ≫ e)).maps j).toFun (mapTuple_restrict_genTuple X e i)).trans
        ((hg n' (θ ≫ e) j i).trans (Eq.trans ?_ (congrArg (Y.restrict e j) (hg n θ j i)).symm))
      change (Y.obj j).baseChangeMap _ _ ((tensorForms Y.alg.1).map (θ ≫ e)).hom _ = _
      rw [(tensorForms Y.alg.1).map_comp]
      exact SemifreeModule.baseChangeMap_comp _ _ _ _ _
    refine main _ ?_
    exact congrArg (fun α => fibre α j) (Category.id_comp G.indexHom)
  · refine X.hom_ext_gen hG.symm rfl fun j i => ?_
    refine (hg d (𝟙 d) j i).trans ?_
    change (Y.obj j).baseChangeMap _ _ ((tensorForms Y.alg.1).map (𝟙 d)).hom _ = _
    rw [(tensorForms Y.alg.1).map_id]
    exact SemifreeModule.baseChangeMap_id _ _

end DerivedGeometry
