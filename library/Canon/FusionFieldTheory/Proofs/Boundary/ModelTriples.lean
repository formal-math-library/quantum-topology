/-
Pairs and triples of objects in the models of targets.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable

/-!
# Pairs and triples of objects in the models of targets

In the model of a target, an injectively fibrant diagram, the restriction of a point over several
labels to compatible projections onto some of them has a point over every family of values, and
every object lies in the component of one over a given object over no labels. So two pairs of
objects with a common component are the pairs of a triple, with all their components as given.

## Main results

* `FusionFieldTheory.Boundary.exists_vertex_of_projections`: gluing along projections.
* `FusionFieldTheory.Boundary.exists_obj_over`: objects over a given one over no labels.
* `FusionFieldTheory.Boundary.exists_pair_of_objects`: pairs with given components.
* `FusionFieldTheory.Boundary.exists_triple_of_pairs`: triples with given overlapping pairs.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart
open CobordismLow (Local.model Local.Index Local.IsTarget)

noncomputable section

namespace FusionFieldTheory.Boundary

section Projections

open CobordismLow.Local

variable {N r : ℕ} {K : Fin N → SimplexCategory} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
  {ι : Type}

/-- **Gluing along projections.** Values over all labels at compatible projections that cover
every label are those of one point of the model. -/
theorem exists_vertex_of_projections [Nonempty ι] (hC : IsTarget C)
    (e : ι → @Quiver.Hom SegalGamma _ r r)
    (he : ∀ i, ∀ β : Fin (r + 1),
      (e i).hom.toFun β = β ∨ (e i).hom.toFun β = (0 : Fin (r + 1)))
    (hcov : ∀ β : Fin r, ∃ i, (e i).hom.toFun β.succ = β.succ)
    (y : ι → ((model C).obj (Index.mk r K)) _⦋0⦌)
    (hy : ∀ i, ((model C).map ((e i, 𝟙 _) : Index.mk r K ⟶ Index.mk r K)).app _ (y i) = y i)
    (hyy : ∀ i j, ((model C).map ((e j, 𝟙 _) : Index.mk r K ⟶ Index.mk r K)).app _ (y i) =
      ((model C).map ((e i, 𝟙 _) : Index.mk r K ⟶ Index.mk r K)).app _ (y j)) :
    ∃ w : ((model C).obj (Index.mk r K)) _⦋0⦌,
      ∀ i, ((model C).map ((e i, 𝟙 _) : Index.mk r K ⟶ Index.mk r K)).app _ w = y i := by
  classical
  let S : ι → Finset (Fin r) := fun i =>
    Finset.univ.filter fun β => (e i).hom.toFun β.succ = β.succ
  let s : LowerSet (Face r K) :=
    ⟨{G | ∃ i, G.2 ⊆ S i}, fun _ _ hle ⟨i, hi⟩ => ⟨i, hle.2.trans hi⟩⟩
  have hmap : ∀ {a b c : Index N} (f : a ⟶ b) (g : b ⟶ c) (x : ((model C).obj a) _⦋0⦌),
      ((model C).map (f ≫ g)).app _ x = ((model C).map g).app _ (((model C).map f).app _ x) :=
    fun f g x => by
      rw [Functor.map_comp]
      rfl
  have hfix : ∀ {d : Index N} (z : Index.mk r K ⟶ d) i, (face z).2 ⊆ S i →
      ((e i, 𝟙 _) : Index.mk r K ⟶ Index.mk r K) ≫ z = z := by
    intro d z i hz
    refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun β => ?_)))
      (Category.id_comp z.2)
    obtain rfl | ⟨β, rfl⟩ := Fin.eq_zero_or_eq_succ (β : Fin (r + 1))
    · exact congrArg z.1.hom.toFun (e i).hom.map_point
    · by_cases hβ : β ∈ S i
      · exact congrArg z.1.hom.toFun (Finset.mem_filter.1 hβ).2
      · have h0 : z.1.hom.toFun (β.succ : Fin (r + 1)) = z.1.hom.toFun (0 : Fin (r + 1)) := by
          by_contra h
          exact hβ (hz (mem_labels.2 fun hh => h (hh.trans z.1.hom.map_point.symm)))
        rcases he i β.succ with h | h
        · exact congrArg z.1.hom.toFun h
        · exact (congrArg z.1.hom.toFun h).trans h0.symm
  have hagree : ∀ {d : Index N} (z : Index.mk r K ⟶ d) i j, (face z).2 ⊆ S i →
      (face z).2 ⊆ S j → ((model C).map z).app _ (y i) = ((model C).map z).app _ (y j) := by
    intro d z i j hi hj
    conv_lhs => rw [← hfix z j hj]
    conv_rhs => rw [← hfix z i hi]
    rw [hmap, hmap, hyy]
  let val : ∀ (d : Index N) (z : Index.mk r K ⟶ d), face z ∈ s → ((model C).obj d) _⦋0⦌ :=
    fun _ z h => ((model C).map z).app _ (y h.choose)
  let f : (part s).toDiagram ⟶ model C :=
    { app := fun d =>
        { app := fun n => ↾fun z => ((model C).obj d).map
            (SimplexCategory.const n.unop ⦋0⦌ 0).op (val d z.1 z.2)
          naturality := fun n n' g => by
            ext z
            exact (congrArg (fun q => ((model C).obj d).map q (val d z.1 z.2))
              (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
              (((model C).obj d).map_comp_apply _ _ _) }
      naturality := fun d d' a => by
        ext n z
        refine Eq.trans ?_ (NatTrans.naturality_apply ((model C).map a) _ (val d z.1 z.2)).symm
        refine congrArg (((model C).obj d').map _) ?_
        refine Eq.trans ?_ (hmap z.1 a (y z.2.choose))
        exact hagree (z.1 ≫ a) _ _ (((part s).mem_app a z.2).choose_spec)
          ((face_comp_le z.1 a).2.trans z.2.choose_spec) }
  have hloc : IsLocal (part s).ι := by
    refine Sub.isLocal_ι_of_le (part_mono (le_top : s ≤ ⊤))
      (isLocal_part_of_boundary le_top fun G _ hG _ => isLocal_boundary (fun h => hG ?_) _)
      (isLocal_part_top (s := ⊤) (Set.mem_univ _))
    obtain ⟨β, hβ⟩ := Finset.card_eq_one.1 h
    obtain ⟨i, hi⟩ := hcov β
    refine ⟨i, ?_⟩
    rw [hβ, Finset.singleton_subset_iff]
    exact Finset.mem_filter.2 ⟨by simp, hi⟩
  let p := Canon.mapSpace.precomp (part s).ι (model C)
  have : Fibration p := fibration_precomp_model _ hC
  have := kanComplex_mapSpace_model hC (part s).toDiagram
  obtain ⟨c, hc⟩ := (hloc.isWeakEquivalence hC).bijective_mapπ₀.2
    (SSet.π₀.mk (Canon.mapSpace.ofHom f))
  obtain ⟨g₀, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  obtain ⟨γ', -, hγ'⟩ := Canon.exists_lift_edge p g₀ 1 γ.edge γ.src_eq
  let g := (Canon.mapSpace (corep (Index.mk r K)) (model C)).δ 0 γ'
  have hg : p.app _ g = Canon.mapSpace.ofHom f :=
    (SSet.δ_naturality_apply p 0 γ').trans (hγ' ▸ γ.tgt_eq)
  refine ⟨(evalModel C _).hom.app _ g, fun i => ?_⟩
  let ei : Index.mk r K ⟶ Index.mk r K := (e i, 𝟙 _)
  have hei : (face ei).2 ⊆ S i := fun β hβ => Finset.mem_filter.2
    ⟨by simp, (he i β.succ).resolve_right (mem_labels.1 hβ)⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (precomp_evalModel (C := C) ei) _)
    g).symm.trans ?_
  change (g.app _).app _ (ei ≫ 𝟙 _, Canon.mapSpace.idSimplex (op ⦋0⦌)) = y i
  rw [Category.comp_id]
  refine Eq.trans (congrArg (fun q => (q.app _).app _
    ((⟨ei, ⟨i, hei⟩⟩ : ((part s).toDiagram.obj _).obj (op ⦋0⦌)),
      Canon.mapSpace.idSimplex (op ⦋0⦌))) hg :) ?_
  refine Eq.trans (congrArg (fun q => ((model C).obj _).map q (val _ ei ⟨i, hei⟩))
    (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 _)))) ?_
  refine (((model C).obj _).map_id_apply _ _).trans ?_
  exact (hagree ei _ i (Exists.choose_spec (⟨i, hei⟩ : ∃ j, (face ei).2 ⊆ S j)) hei).trans
    (hy i)

end Projections

section Labels

open CobordismLow.Local (model Index corep corepMap evalModel)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}

include hC in
/-- Values at compatible projections that cover every label are those of one object. -/
theorem exists_obj_of_projections {r : ℕ} {ι : Type} [Nonempty ι]
    (e : ι → @Quiver.Hom SegalGamma _ r r)
    (he : ∀ i, ∀ β : Fin (r + 1),
      (e i).hom.toFun β = β ∨ (e i).hom.toFun β = (0 : Fin (r + 1)))
    (hcov : ∀ β : Fin r, ∃ i, (e i).hom.toFun β.succ = β.succ) (y : ι → LabelBicat hM r)
    (hy : ∀ i, (labelMap hM (e i)).obj (y i) = y i)
    (hyy : ∀ i j, (labelMap hM (e j)).obj (y i) = (labelMap hM (e i)).obj (y j)) :
    ∃ w : LabelBicat hM r, ∀ i, (labelMap hM (e i)).obj w = y i := by
  obtain ⟨w, hw⟩ := exists_vertex_of_projections
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC) e he hcov
    (fun i => (y i).mark) (fun i => congrArg MarkedBicat.mark (hy i))
    (fun i j => congrArg MarkedBicat.mark (hyy i j))
  exact ⟨⟨w⟩, fun i => congrArg MarkedBicat.mk (hw i)⟩

include hC in
/-- **Objects over a given one over no labels.** Every object is in the component of one over a
given object over no labels. -/
theorem exists_obj_over {m : ℕ} (o : LabelBicat hM noLabel) (x : LabelBicat hM m) :
    ∃ x' : LabelBicat hM m, (labelMap hM (gammaToZero m)).obj x' = o ∧
      SSet.π₀.mk x.mark = SSet.π₀.mk x'.mark := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  let K : Fin 2 → SimplexCategory := (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)
  let a : Index.mk m K ⟶ Index.mk 0 K := (gammaToZero m, 𝟙 _)
  let s : Index.mk 0 K ⟶ Index.mk m K := (SegalGamma.unitHom (m : SegalGamma), 𝟙 _)
  have hs : s ≫ a = 𝟙 _ :=
    Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun β =>
      Subsingleton.elim (α := Fin 1) _ _))) (Category.id_comp _)
  have : IsSplitMono (corepMap a) := IsSplitMono.mk' ⟨corepMap s, by
    rw [CobordismLow.Local.corepMap_comp, hs]
    ext d n z
    exact Category.id_comp z⟩
  let p := Canon.mapSpace.precomp (corepMap a) (model C)
  have : Fibration p := CobordismLow.Local.fibration_precomp_model _ hT
  have := CobordismLow.Local.kanComplex_mapSpace_model hT (corep (Index.mk 0 K))
  let v := (evalModel C (Index.mk m K)).inv.app (op ⦋0⦌) x.mark
  have hv : p.app _ v =
      (evalModel C (Index.mk 0 K)).inv.app _ ((labelMap hM (gammaToZero m)).obj x).mark := by
    have h := CobordismLow.Local.precomp_evalModel (C := C) a
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h _) v).trans ?_
    exact congrArg (fun t => (evalModel C (Index.mk 0 K)).inv.app _ (((model C).map a).app _ t))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (evalModel C _).inv_hom_id _) x.mark)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ ((congrArg SSet.π₀.mk hv).trans
    (π₀_mk_app_eq (evalModel C (Index.mk 0 K)).inv (π₀_eq_of_noLabel _ o)))
  obtain ⟨γ', hγ'₁, hγ'⟩ := Canon.exists_lift_edge p v 1 γ.edge γ.src_eq
  let g := (Canon.mapSpace (corep (Index.mk m K)) (model C)).δ 0 γ'
  have hg : p.app _ g = (evalModel C (Index.mk 0 K)).inv.app _ o.mark :=
    (SSet.δ_naturality_apply p 0 γ').trans (hγ' ▸ γ.tgt_eq)
  refine ⟨⟨(evalModel C (Index.mk m K)).hom.app _ g⟩, congrArg MarkedBicat.mk ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (CobordismLow.Local.precomp_evalModel (C := C) a) _) g).symm.trans ?_
    refine (congrArg ((evalModel C (Index.mk 0 K)).hom.app _) hg).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (evalModel C _).inv_hom_id _) o.mark
  · refine Eq.trans ?_ (π₀_mk_app_eq (evalModel C (Index.mk m K)).hom
      (SSet.π₀.sound (SSet.Edge.mk γ' hγ'₁ rfl)))
    exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
      (NatTrans.congr_app (evalModel C (Index.mk m K)).inv_hom_id _) x.mark :).symm

include hC in
/-- **Pairs with given components.** Two objects over one object over no labels are the
components of an object over two labels. -/
theorem exists_pair_of_objects {a b : LabelBicat hM oneLabel}
    (h : (labelMap hM (gammaToZero 1)).obj a = (labelMap hM (gammaToZero 1)).obj b) :
    ∃ w : LabelBicat hM twoLabel,
      (labelMap hM fstLabel).obj w = a ∧ (labelMap hM sndLabel).obj w = b := by
  obtain ⟨w, hw⟩ := exists_obj_of_projections hC (ι := Fin 2)
    ![fstLabel ≫ inlLabel, sndLabel ≫ inrLabel]
    (by decide) (by decide) ![(labelMap hM inlLabel).obj a, (labelMap hM inrLabel).obj b]
    (fun i => by
      fin_cases i
      exacts [(labelMap_obj_comp hM (SegalGamma.hom_ext (by decide +revert)) a).symm,
        (labelMap_obj_comp hM (SegalGamma.hom_ext (by decide +revert)) b).symm])
    (fun i j => by
      have key : (labelMap hM (sndLabel ≫ inrLabel)).obj ((labelMap hM inlLabel).obj a) =
          (labelMap hM (fstLabel ≫ inlLabel)).obj ((labelMap hM inrLabel).obj b) := by
        refine (labelMap_obj_comp hM (h := gammaToZero 1 ≫ SegalGamma.unitHom twoLabel)
          (SegalGamma.hom_ext (by decide +revert)) a).symm.trans ?_
        refine (labelMap_obj_comp hM rfl a).trans
          ((congrArg (labelMap hM (SegalGamma.unitHom twoLabel)).obj h).trans ?_)
        refine (labelMap_obj_comp hM rfl b).symm.trans ?_
        exact labelMap_obj_comp hM (SegalGamma.hom_ext (by decide +revert)) b
      fin_cases i <;> fin_cases j
      exacts [rfl, key, key.symm, rfl])
  refine ⟨w, ?_, ?_⟩
  · refine (labelMap_obj_comp hM (g := fstLabel ≫ inlLabel)
      (SegalGamma.hom_ext (by decide +revert)) w).trans
        ((congrArg (labelMap hM fstLabel).obj (hw 0)).trans ?_)
    exact (labelMap_obj_comp hM (h := 𝟙 oneLabel) (SegalGamma.hom_ext (by decide +revert))
      a).symm.trans (obj_idLabel a)
  · refine (labelMap_obj_comp hM (g := sndLabel ≫ inrLabel)
      (SegalGamma.hom_ext (by decide +revert)) w).trans
        ((congrArg (labelMap hM sndLabel).obj (hw 1)).trans ?_)
    exact (labelMap_obj_comp hM (h := 𝟙 oneLabel) (SegalGamma.hom_ext (by decide +revert))
      b).symm.trans (obj_idLabel b)

/-- Two labels put first and second of three. -/
abbrev headPut : twoLabel ⟶ threeLabel := SegalGamma.ofFun ![1, 2]

/-- Two labels put second and third of three. -/
abbrev lastPut : twoLabel ⟶ threeLabel := SegalGamma.ofFun ![2, 3]

/-- One label put second of three. -/
abbrev midPut : oneLabel ⟶ threeLabel := SegalGamma.ofFun ![2]

include hC in
/-- **Triples with given overlapping pairs.** Two pairs with one common component are the pairs
of an object over three labels. -/
theorem exists_triple_of_pairs {l r : LabelBicat hM twoLabel}
    (h : (labelMap hM sndLabel).obj l = (labelMap hM fstLabel).obj r) :
    ∃ z : LabelBicat hM threeLabel, (labelMap hM headPair).obj z = l ∧
      (labelMap hM lastPair).obj z = r := by
  obtain ⟨z, hz⟩ := exists_obj_of_projections hC (ι := Fin 2)
    ![headPair ≫ headPut, lastPair ≫ lastPut]
    (by decide) (by decide) ![(labelMap hM headPut).obj l, (labelMap hM lastPut).obj r]
    (fun i => by
      fin_cases i
      exacts [(labelMap_obj_comp hM (SegalGamma.hom_ext (by decide +revert)) l).symm,
        (labelMap_obj_comp hM (SegalGamma.hom_ext (by decide +revert)) r).symm])
    (fun i j => by
      have key : (labelMap hM (lastPair ≫ lastPut)).obj ((labelMap hM headPut).obj l) =
          (labelMap hM (headPair ≫ headPut)).obj ((labelMap hM lastPut).obj r) := by
        refine (labelMap_obj_comp hM (h := sndLabel ≫ midPut)
          (SegalGamma.hom_ext (by decide +revert)) l).symm.trans ?_
        refine (labelMap_obj_comp hM rfl l).trans ((congrArg (labelMap hM midPut).obj h).trans ?_)
        refine (labelMap_obj_comp hM rfl r).symm.trans ?_
        exact labelMap_obj_comp hM (SegalGamma.hom_ext (by decide +revert)) r
      fin_cases i <;> fin_cases j
      exacts [rfl, key, key.symm, rfl])
  refine ⟨z, ?_, ?_⟩
  · refine (labelMap_obj_comp hM (g := headPair ≫ headPut)
      (SegalGamma.hom_ext (by decide +revert)) z).trans
        ((congrArg (labelMap hM headPair).obj (hz 0)).trans ?_)
    exact (labelMap_obj_comp hM (h := 𝟙 twoLabel) (SegalGamma.hom_ext (by decide +revert))
      l).symm.trans (obj_idLabel l)
  · refine (labelMap_obj_comp hM (g := lastPair ≫ lastPut)
      (SegalGamma.hom_ext (by decide +revert)) z).trans
        ((congrArg (labelMap hM lastPair).obj (hz 1)).trans ?_)
    exact (labelMap_obj_comp hM (h := 𝟙 twoLabel) (SegalGamma.hom_ext (by decide +revert))
      r).symm.trans (obj_idLabel r)

end Labels

end FusionFieldTheory.Boundary
