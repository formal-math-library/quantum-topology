import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.TensorFamily
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.VectRigid.FreeOperators

/-!
# The tensor product of two semifree modules by strict multilinear maps

The universal bilinear map to the tensor product of two semifree modules, the projections of a
pair and the map induced on tensor products by a map of generators of the first factor.

## Main definitions and results

* `DerivedGeometry.pairMul M N`: the universal bilinear map.
* `DerivedGeometry.exists_pairMul_gensEquiv`, `DerivedGeometry.exists_tupleProjection_gensEquiv`:
  they send tuples of generators to generators.
* `DerivedGeometry.exists_pairTensor_map`: the map of tensor products induced by two maps.
* `DerivedGeometry.exists_tensor_map`: the map of tensor products induced by a map of first
  factors that sends generators to generators.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The tuple of two modules. -/
abbrev pairTuple (M N : SemifreeModule R.1.obj) : SemifreeOperators R.1 :=
  ⟨FinPtd.of 2, ![M, N]⟩

/-- The tensor product of two modules. -/
noncomputable abbrev pairTensor (M N : SemifreeModule R.1.obj) : SemifreeModule R.1.obj :=
  semifreeTensor (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ

/-- The universal bilinear map. -/
noncomputable def pairMul (M N : SemifreeModule R.1.obj) :
    pairTuple M N ⟶ oneOperators R (pairTensor M N) :=
  ⟨⟨𝟙 R.1, FinPtd.fold.{u} 2, fun j =>
    (fibre_fold.{u} 2 j).symm ▸ semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ⟩, rfl⟩

theorem pairMul_maps (M N : SemifreeModule R.1.obj) (j : Fin 1) :
    ((pairMul M N).1.maps j).toFun =
      (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).toFun :=
  MultilinearMap.toFun_eqRec _ _

/-- The universal bilinear map sends tuples of generators bijectively to generators. -/
theorem exists_pairMul_gensEquiv (M N : SemifreeModule R.1.obj) :
    ∃ b : ∀ j, ((oneOperators R (pairTensor M N)).obj j).basis ≃
        Gens (pairTuple M N).obj (fibre (pairMul M N).1.indexHom j),
      ∀ j i, ((pairMul M N).1.maps j).value (genTuple (b j i)) =
        ((oneOperators R (pairTensor M N)).obj j).gen i := by
  refine ⟨fun j => Equiv.cast (congrArg (Gens (pairTuple M N).obj) (fibre_fold.{u} 2 j).symm),
    fun j i => ?_⟩
  have h := sum_degree_genTuple_cast (M := (pairTuple M N).obj) (fibre_fold.{u} 2 j).symm i
  refine DGModule.Homog.ext (h.1.trans (sum_degree_genTuple (M := (pairTuple M N).obj) i)) ?_
  change ((pairMul M N).1.maps j).toFun _ = _
  erw [h.2, pairMul_maps, semifreeTensorMap_genTuple]

/-- A projection sends tuples of generators bijectively to generators. -/
theorem exists_tupleProjection_gensEquiv (X : SemifreeOperators R.1) (a : Fin X.index.card) :
    ∃ b : ∀ j, ((oneOperators R (X.obj a)).obj j).basis ≃
        Gens X.obj (fibre (tupleProjection X a).1.indexHom j),
      ∀ j i, ((tupleProjection X a).1.maps j).value (genTuple (b j i)) =
        ((oneOperators R (X.obj a)).obj j).gen i := by
  refine ⟨fun j => gensSingleEquiv X.obj a (fibre_rho.{u} X.index.card a j), fun j i => ?_⟩
  have hg := genTuple_gensSingleEquiv X.obj a (fibre_rho.{u} X.index.card a j) i
  refine DGModule.Homog.ext ?_ (congrArg DGModule.Homog.val hg :)
  refine (Finset.sum_congr (fibre_rho.{u} X.index.card a j) fun _ _ => rfl).trans
    ((Finset.sum_singleton _ a).trans ?_)
  exact congrArg DGModule.Homog.degree hg

/-- The maps of a pair with maps of both members. -/
noncomputable def pairMap {M M' N N' : SemifreeModule R.1.obj}
    (f : M.toDGModule ⟶ M'.toDGModule) (g : N.toDGModule ⟶ N'.toDGModule) :
    pairTuple M N ⟶ pairTuple M' N' :=
  ⟨ModuleTuple.unaryHom (X := (pairTuple M N).toModuleTuple)
    (Y := (pairTuple M' N').toModuleTuple) (𝟙 R.1) (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
    (Fin.cases (ModuleTuple.toRestrictId f) fun i =>
      Fin.cases (ModuleTuple.toRestrictId g) (fun i => i.elim0) i), rfl⟩

/-- A map of pairs followed by a projection is the projection followed by the member map. -/
theorem pairMap_tupleProjection {M M' N N' : SemifreeModule R.1.obj}
    (f : M.toDGModule ⟶ M'.toDGModule) (g : N.toDGModule ⟶ N'.toDGModule) :
    pairMap f g ≫ tupleProjection (pairTuple M' N') 0 =
        tupleProjection (pairTuple M N) 0 ≫ chainMapHom (DGModule.homCycleOfHom f) ∧
      pairMap f g ≫ tupleProjection (pairTuple M' N') 1 =
        tupleProjection (pairTuple M N) 1 ≫ chainMapHom (DGModule.homCycleOfHom g) := by
  constructor <;>
  · refine Subtype.ext (ModuleTuple.Hom.ext rfl ((Category.id_comp _).trans
      (Category.comp_id _).symm) fun j x => ?_)
    refine (ModuleTuple.comp_unaryHom_maps (X := (pairTuple M' N').toModuleTuple) _ _ _ _ _
      (pairMap f g).1 j x).trans ?_
    refine Eq.trans ?_ (comp_maps_eq_of_not_crosses (tupleProjection (pairTuple M N) _)
      (chainMapHom _) j ?_ x (fun _ => x _) ?_).symm
    · rfl
    · rintro a b ⟨-, i, i', -, -, h⟩
      exact absurd h (Fin.fin_one_eq_zero i ▸ Fin.fin_one_eq_zero i' ▸ lt_irrefl _)
    · intro b _
      exact ⟨rfl, (Finset.sum_congr (fibre_rho.{u} 2 _ b) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)⟩

/-- Two maps induce one of tensor products, compatibly with the universal bilinear maps; its
value on a pair of generators is the bilinear value of theirs. -/
theorem exists_pairTensor_map {M M' N N' : SemifreeModule R.1.obj}
    (f : M.toDGModule ⟶ M'.toDGModule) (g : N.toDGModule ⟶ N'.toDGModule) :
    ∃ h : (pairTensor M N).toDGModule ⟶ (pairTensor M' N').toDGModule,
      pairMul M N ≫ chainMapHom (DGModule.homCycleOfHom h) = pairMap f g ≫ pairMul M' N' ∧
        ∀ (b : (pairTensor M N).basis)
          (y : ∀ c : Fin 2, ((pairTuple M' N').obj c).toDGModule.Homog),
          (y (0 : Fin 2)).degree = M.degree (b ⟨0, Finset.mem_univ _⟩) →
          (y (0 : Fin 2)).val = f.toLinearMap (M.gen (b ⟨0, Finset.mem_univ _⟩)).val →
          (y (1 : Fin 2)).degree = N.degree (b ⟨1, Finset.mem_univ _⟩) →
          (y (1 : Fin 2)).val = g.toLinearMap (N.gen (b ⟨1, Finset.mem_univ _⟩)).val →
          h.toLinearMap ((pairTensor M N).gen b).val =
            (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M' N').obj Finset.univ).toFun y := by
  let X := pairTuple M N
  let X' := pairTuple M' N'
  let T := pairTensor M N
  let T' := pairTensor M' N'
  let F : X ⟶ oneOperators R T' := pairMap f g ≫ pairMul M' N'
  obtain ⟨e, he⟩ := exists_pairMul_gensEquiv M N
  have hF : ∀ (χ : R.1 ⟶ R.1) (γ : X.index ⟶ (oneOperators R T').index),
      χ = F.1.algHom → γ = F.1.indexHom →
      ∃ F' : MultilinearMap χ.hom (fun a => (X.obj a).toDGModule) (Koszul.fibre γ (0 : Fin 1))
          T'.toDGModule,
        F'.toFun = (F.1.maps (0 : Fin 1)).toFun := by
    rintro _ _ rfl rfl
    exact ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ := hF (𝟙 R.1 ≫ 𝟙 R.1) ((pairMul M N).1.indexHom ≫ 𝟙 _)
    ((Category.comp_id _).trans F.2.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨G, hG, -⟩ := existsUnique_comp_eq (M₀ := X.obj) (Y := fun _ => T) (pairMul M N).1.maps e
    he (isPreimage_fibre (pairMul M N).1.indexHom (𝟙 (oneOperators R T).index) (0 : Fin 1)) F'
  obtain ⟨h, hh⟩ := MultilinearMap.exists_hom_eq G
    (ModuleTuple.fibre_id (n := (oneOperators R T).index) (0 : Fin 1))
  have heq : pairMul M N ≫ chainMapHom (DGModule.homCycleOfHom h) = F := by
    refine Subtype.ext (ModuleTuple.Hom.ext ((Category.comp_id _).trans F.2.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) fun j x => ?_)
    obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
    refine Eq.trans ?_ ((congrArg (fun G' => MultilinearMap.toFun G' x) hG).trans (congrFun hF' x))
    change ((crossing _ _ _).negOnePow : ℤ) • _ = ((crossing _ _ _).negOnePow : ℤ) • _
    exact congrArg _ (hh _).symm
  refine ⟨h, heq, fun b y hd₀ hv₀ hd₁ hv₁ => ?_⟩
  let x := genTuple (M := X.obj) (S := Finset.univ) b
  have hmul : ∀ j : Fin 1, ((pairMul M N).1.maps j).toFun x = (T.gen b).val ∧
      ∑ a ∈ Koszul.fibre (pairMul M N).1.indexHom j, (x a).degree = T.degree b := fun j => by
    refine ⟨(congrFun (pairMul_maps M N j) x).trans (semifreeTensorMap_genTuple _ _ _ b), ?_⟩
    exact (Finset.sum_congr (fibre_fold.{u} 2 j) fun _ _ => rfl).trans
      (sum_degree_genTuple (M := X.obj) b)
  have hx₁ : (F.1.maps (0 : Fin 1)).toFun x = h.toLinearMap (T.gen b).val := by
    rw [← heq]
    refine comp_maps_eq_of_not_crosses (pairMul M N) (chainMapHom _) (0 : Fin 1) ?_ x
      (fun _ => T.gen b) fun j _ => hmul j
    rintro a c ⟨-, i, i', -, -, hlt⟩
    exact absurd hlt (Fin.fin_one_eq_zero i ▸ Fin.fin_one_eq_zero i' ▸ lt_irrefl _)
  rw [← hx₁]
  refine (comp_maps_eq_of_not_crosses (pairMap f g) (pairMul M' N') (0 : Fin 1) ?_ x y ?_).trans ?_
  · rintro a c ⟨hlt, i, i', hi, hi', hlt'⟩
    obtain rfl := Option.some_injective _ hi
    obtain rfl := Option.some_injective _ hi'
    exact lt_asymm hlt hlt'
  · intro c _
    have hsum : ∀ c : Fin 2, ∑ a ∈ Koszul.fibre (pairMap f g).1.indexHom c,
        (x a).degree = (x c).degree := fun c =>
      (Finset.sum_congr (ModuleTuple.fibre_id (n := X.index) c) fun _ _ => rfl).trans
        (Finset.sum_singleton _ _)
    refine ⟨?_, (hsum c).trans ?_⟩
    · refine (ModuleTuple.unaryHom_maps (X := X.toModuleTuple) (Y := X'.toModuleTuple)
        _ _ _ _ _ c x).trans ?_
      simp only [x, id_eq]
      rw [genTuple_of_mem (M := X.obj) b (Finset.mem_univ c)]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) c
      · exact hv₀.symm
      · exact hv₁.symm
    · simp only [x]
      rw [genTuple_of_mem (M := X.obj) b (Finset.mem_univ c)]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) c
      · exact hd₀.symm
      · exact hd₁.symm
  · rw [pairMul_maps]

/-- A map of first factors that sends generators to generators induces one of tensor products
that does too, compatibly with the universal bilinear maps. -/
theorem exists_tensor_map {M M' : SemifreeModule R.1.obj} (N : SemifreeModule R.1.obj)
    (f : M.toDGModule ⟶ M'.toDGModule) (φ : M.basis → M'.basis)
    (hφ : ∀ i, f.toLinearMap (M.gen i).val = (M'.gen (φ i)).val)
    (hdeg : ∀ i, M'.degree (φ i) = M.degree i) :
    ∃ (h : (pairTensor M N).toDGModule ⟶ (pairTensor M' N).toDGModule)
      (ι : (pairTensor M N).basis → (pairTensor M' N).basis),
      pairMul M N ≫ chainMapHom (DGModule.homCycleOfHom h) =
          pairMap f (𝟙 _) ≫ pairMul M' N ∧
        (∀ b, h.toLinearMap ((pairTensor M N).gen b).val = ((pairTensor M' N).gen (ι b)).val) ∧
        ∀ b, ι b ⟨0, Finset.mem_univ _⟩ = φ (b ⟨0, Finset.mem_univ _⟩) ∧
          ι b ⟨1, Finset.mem_univ _⟩ = b ⟨1, Finset.mem_univ _⟩ := by
  obtain ⟨h, heq, hval⟩ := exists_pairTensor_map f (𝟙 N.toDGModule)
  let ι : (pairTensor M N).basis → (pairTensor M' N).basis := fun b a => Fin.cases
    (motive := fun l => ((pairTuple M' N).obj l).basis) (φ (b ⟨0, Finset.mem_univ _⟩))
    (fun i => Fin.cases (motive := fun l => ((pairTuple M' N).obj l.succ).basis)
      (b ⟨1, Finset.mem_univ _⟩) (fun i => i.elim0) i) a.1
  refine ⟨h, ι, heq, fun b => ?_, fun _ => ⟨rfl, rfl⟩⟩
  let y := genTuple (M := (pairTuple M' N).obj) (S := Finset.univ) (ι b)
  have h₀ : y (0 : Fin 2) = M'.gen (φ (b ⟨0, Finset.mem_univ _⟩)) :=
    genTuple_of_mem (M := (pairTuple M' N).obj) (ι b) (Finset.mem_univ _)
  have h₁ : y (1 : Fin 2) = N.gen (b ⟨1, Finset.mem_univ _⟩) :=
    genTuple_of_mem (M := (pairTuple M' N).obj) (ι b) (Finset.mem_univ _)
  refine (hval b y ((congrArg DGModule.Homog.degree h₀).trans (hdeg _))
    ((congrArg DGModule.Homog.val h₀).trans (hφ _).symm) (congrArg DGModule.Homog.degree h₁)
    (congrArg DGModule.Homog.val h₁)).trans (semifreeTensorMap_genTuple _ _ _ _)

end DerivedGeometry
