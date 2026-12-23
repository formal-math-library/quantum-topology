import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.SemifreeInduction
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.DerivedGeometry.DGModule.Recursion

/-!
# Maps of tuples of semifree modules fibre over maps of algebras

Over a `ℚ`-algebra a horn of maps of tuples of semifree modules over a simplex of maps of algebras
has a filler over that simplex.  The values on the tuples of generators are chosen by induction on
the rank: the faces are filled in a simplicial abelian group and the error in the differential is
corrected by a primitive that vanishes on the horn.

## Main definitions and results

* `DerivedGeometry.SemifreeTuple.degreePart`: the elements of one degree at all levels.
* `DerivedGeometry.fibration_moduleTuplesToAlgebras_map`: the Kan fibration.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject SSet HomotopicalAlgebra
  SSet.modelCategoryQuillen DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeTuple

variable (Y : SemifreeTuple k)

/-- The elements of degree `D` of the module at one position at all levels, as a simplicial
abelian group. -/
noncomputable def degreePart (j : Fin Y.index.card) (D : ℤ) :
    SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (((Y.level d).obj j).deg D)
  map g := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x => ⟨Y.restrict g j x.1, Y.restrict_mem g j x.2⟩)
    fun x y => Subtype.ext (map_add (Y.restrict g j) x.1 y.1))
  map_id d := by
    ext x
    change (Y.obj j).baseChangeMap _ _ ((tensorForms Y.alg.1).map (𝟙 d)).hom x.1 = x.1
    rw [(tensorForms Y.alg.1).map_id]
    exact SemifreeModule.baseChangeMap_id _ _
  map_comp f g := by
    ext x
    change (Y.obj j).baseChangeMap _ _ ((tensorForms Y.alg.1).map (f ≫ g)).hom x.1 = _
    rw [(tensorForms Y.alg.1).map_comp]
    exact SemifreeModule.baseChangeMap_comp _ _ _ _ _

end SemifreeTuple

open SemifreeTuple

variable {X Y : SemifreeTuple k}

/-- Restricting a value on a tuple of generators gives the value of the restricted simplex. -/
lemma restrict_value_genTuple {d d' : SimplexCategoryᵒᵖ}
    (F : (SimplicialCategory.sHom X.forms Y.forms).obj d) (θ : d ⟶ d') (j : Fin Y.index.card)
    {S : Finset (Fin X.index.card)} (i : Gens (X.levelModule d) S) :
    Y.restrict θ j (((F.app d (𝟙 d)).maps j).toFun (genTuple i)) =
      ((((SimplicialCategory.sHom X.forms Y.forms).map θ F).app d' (𝟙 d')).maps j).toFun
        (genTuple (M := X.levelModule d') i) :=
  (restrict_maps_genTuple F θ j i).symm.trans
    (congrArg (fun η : d ⟶ d' => ((F.app d' η).maps j).toFun
      (genTuple (M := X.levelModule d') i)) (Category.comp_id θ).symm)

/-- Elements that agree wherever the faces of a horn agree form a horn. -/
theorem isHorn_of_isCompatible {A : SimplicialObject AddCommGrpCat.{u}} {X : SSet.{u}} {n : ℕ}
    {v : Fin (n + 2)} {t : ∀ c : Fin (n + 2), c ≠ v → ((Δ[n] : SSet.{u}) ⟶ X)}
    (ht : horn.IsCompatible t) {x : Fin (n + 2) → A _⦋n⦌}
    (h : ∀ (c c' : Fin (n + 2)) (hc : c ≠ v) (hc' : c' ≠ v) (d : SimplexCategoryᵒᵖ)
      (θ θ' : op ⦋n⦌ ⟶ d), X.map θ (yonedaEquiv (t c hc)) = X.map θ' (yonedaEquiv (t c' hc')) →
        A.map θ (x c) = A.map θ' (x c')) : IsHorn v x := by
  cases n with
  | zero => trivial
  | succ m =>
    intro p q hpq hq hp
    have e := congrArg yonedaEquiv (ht p.castSucc q.succ hp hq (Fin.castSucc_lt_succ_iff.2 hpq))
    simp only [stdSimplex.yonedaEquiv_δ_comp, Fin.pred_succ, Fin.castPred_castSucc] at e
    exact h _ _ hq hp _ _ _ e.symm

/-- Over a `ℚ`-algebra, taking the algebra part is a Kan fibration on the simplices of maps
between two tuples of semifree modules. -/
theorem fibration_moduleTuplesToAlgebras_map [Algebra ℚ k] (P Q : (moduleTuples k).Obj) :
    Fibration ((moduleTuplesToAlgebras k).map P Q) := by
  rw [fibration_iff, J]
  intro _ _ i hi
  simp only [MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨v⟩⟩ := hi
  refine ⟨fun {t b} sq => ?_⟩
  let X₀ : SemifreeTuple k := P
  let Y₀ : SemifreeTuple k := Q
  let E : SSet.{u} := SimplicialCategory.sHom X₀.forms Y₀.forms
  let d : SimplexCategoryᵒᵖ := op ⦋n + 1⦌
  let δ (c : Fin (n + 2)) : d ⟶ op ⦋n⦌ := (SimplexCategory.δ c).op
  let tt : (Λ[n + 1, v] : SSet.{u}) ⟶ (tupleMaps X₀ Y₀ : SSet.{u}) := t
  let bb : Δ[n + 1] ⟶ (mapsUnderForms X₀.alg.1 Y₀.alg.1 : SSet.{u}) := b
  let ψ : (SimplicialCategory.sHom (tensorForms X₀.alg.1) (tensorForms Y₀.alg.1)).obj d :=
    (yonedaEquiv bb).1
  let F (c : Fin (n + 2)) (hc : c ≠ v) : E _⦋n⦌ := (yonedaEquiv (horn.ι v c hc ≫ tt)).1
  have hA : ∀ c hc, (algebraPart X₀ Y₀).app _ (F c hc) =
      (SimplicialCategory.sHom (tensorForms X₀.alg.1) (tensorForms Y₀.alg.1)).map (δ c) ψ := by
    intro c hc
    have e := congrArg (fun u : (Λ[n + 1, v] : SSet.{u}) ⟶
      (mapsUnderForms X₀.alg.1 Y₀.alg.1 : SSet.{u}) => (yonedaEquiv (horn.ι v c hc ≫ u)).1) sq.w
    exact e.trans (congrArg Subtype.val
      ((congrArg yonedaEquiv (horn.ι_ι_assoc v c hc bb)).trans
        (stdSimplex.yonedaEquiv_δ_comp _ _)))
  -- the common map of positions
  let vertex : (Λ[n + 1, v] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.const (n + 1) v (op ⦋0⦌), by
    rw [mem_horn_iff]
    intro h
    obtain ⟨c, hc⟩ := exists_ne v
    have : c ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.const.{u} (n + 1) v (op ⦋0⦌))) ∪ {v} := h ▸ Set.mem_univ c
    rcases this with ⟨_, rfl⟩ | rfl
    · exact hc rfl
    · exact hc rfl⟩
  let α : X₀.index ⟶ Y₀.index := ((tt.app _ vertex).1.app (op ⦋0⦌) (𝟙 _)).indexHom
  have hI : ∀ c hc, ((F c hc).app (op ⦋n⦌) (𝟙 _)).indexHom = α := by
    intro c hc
    obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq hc.symm
    let θ : op ⦋n⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋n⦌ v').op
    have hq : (Λ[n + 1, v] : SSet.{u}).map θ (yonedaEquiv (horn.ι v c hc)) = vertex := by
      refine Subtype.ext (stdSimplex.objEquiv.injective ?_)
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      exact hv'
    have h : E.map θ (F c hc) = (tt.app _ vertex).1 := by
      rw [← hq, NatTrans.naturality_apply tt θ]
      refine congrArg (fun z => (((tupleMaps X₀ Y₀ : SSet.{u})).map θ z).1) ?_
      exact yonedaEquiv_comp _ _
    change _ = ((tt.app _ vertex).1.app (op ⦋0⦌) (𝟙 _)).indexHom
    rw [← h]
    exact ((indexHom_restrict k (F c hc) (𝟙 _) θ).symm.trans
      (congrArg (fun η => ((F c hc).app (op ⦋0⦌) η).indexHom)
        ((Category.id_comp θ).trans (Category.comp_id θ).symm)))
  have hcompat := horn.IsCompatible.of_hom tt
  have key : ∀ j : Fin Y₀.index.card,
      ∃ g : MultilinearMap (ψ.app d (𝟙 d)).hom (X₀.level d).obj (fibre α j) ((Y₀.level d).obj j),
        ∀ (i : Gens (X₀.levelModule d) (fibre α j)) (c : Fin (n + 2)) (hc : c ≠ v),
          Y₀.restrict (δ c) j (g.toFun (genTuple i)) =
            (((F c hc).app (op ⦋n⦌) (𝟙 _)).maps j).toFun
              (genTuple (M := X₀.levelModule (op ⦋n⦌)) i) := by
    intro j
    refine exists_multilinearMap_of_step (M := X₀.levelModule d) _ (fibre α j) _
      (fun i w => ∀ c hc, Y₀.restrict (δ c) j w =
        (((F c hc).app (op ⦋n⦌) (𝟙 _)).maps j).toFun
          (genTuple (M := X₀.levelModule (op ⦋n⦌)) i)) ?_
    intro f hf i hlow hdz
    let D : ℤ := ∑ a : fibre α j, (X₀.levelModule d a.1).degree (i a)
    let val (c : Fin (n + 2)) (hc : c ≠ v) : ((Y₀.level (op ⦋n⦌)).obj j).carrier :=
      (((F c hc).app (op ⦋n⦌) (𝟙 _)).maps j).toFun (genTuple (M := X₀.levelModule (op ⦋n⦌)) i)
    have hval : ∀ c hc, val c hc ∈ ((Y₀.level (op ⦋n⦌)).obj j).deg D := by
      intro c hc
      have h := (((F c hc).app (op ⦋n⦌) (𝟙 _)).maps j).mem'
        (genTuple (M := X₀.levelModule (op ⦋n⦌)) i)
      have e : ∑ a ∈ fibre ((F c hc).app (op ⦋n⦌) (𝟙 _)).indexHom j,
          (genTuple (M := X₀.levelModule (op ⦋n⦌)) i a).degree = D := by
        rw [hI c hc]
        exact sum_degree_genTuple _
      rwa [e] at h
    -- the faces of the value form a horn
    let x : Fin (n + 2) → Y₀.degreePart j D _⦋n⦌ := fun c =>
      if hc : c ≠ v then ⟨val c hc, hval c hc⟩ else 0
    have hxj : ∀ c (hc : c ≠ v), x c = ⟨val c hc, hval c hc⟩ := fun c hc => dif_pos hc
    have hx : IsHorn v x := isHorn_of_isCompatible hcompat fun c c' hc hc' d' θ θ' e => by
      rw [hxj _ hc, hxj _ hc']
      exact Subtype.ext ((restrict_value_genTuple (F c hc) θ j i).trans
        ((congrArg (fun H : (tupleMaps X₀ Y₀).obj d' => ((H.1.app _ (𝟙 _)).maps j).toFun
          (genTuple (M := X₀.levelModule d') i)) e).trans
            (restrict_value_genTuple (F c' hc') θ' j i).symm))
    obtain ⟨v₀, hv₀⟩ := exists_horn_eq hx
    -- the prescribed differential restricts to the differentials of the faces
    let z := prescribedBoundary f i
    have hface : ∀ c (hc : c ≠ v), Y₀.restrict (δ c) j z =
        ((Y₀.level (op ⦋n⦌)).obj j).d (val c hc) := by
      intro c hc
      let G := (F c hc).app (op ⦋n⦌) (𝟙 _)
      have hG : ∀ (S T : Finset (Fin X₀.index.card)) (g : MultilinearMap G.algHom.hom
          (X₀.level (op ⦋n⦌)).obj S ((Y₀.level (op ⦋n⦌)).obj j)), S = T →
          IsGradedMultilinear G.algHom.hom (X₀.level (op ⦋n⦌)).obj T
            ((Y₀.level (op ⦋n⦌)).obj j) 0 0 g.toFun ∧
          ∀ x, ((Y₀.level (op ⦋n⦌)).obj j).d (g.toFun x) = ∑ a ∈ T,
            ((before T a fun b => (x b).degree).negOnePow : ℤ) •
              g.toFun (DGModule.slot x a (x a).boundary) := by
        rintro S _ g rfl
        exact ⟨g.isGradedMultilinear, g.d_apply'⟩
      obtain ⟨hGj, hGd⟩ := hG _ _ (G.maps j) (congrArg (fun β => fibre β j) (hI c hc))
      have hpost := hf.postcomp (Y₀.restrict (δ c) j) (Y₀.restrict_mem (δ c) j)
        (Y₀.restrict_smul (δ c) j)
      have hpre := hGj.precomp (χ := (X₀.levelMap (δ c)).algHom.hom) (M' := (X₀.level d).obj)
        (X₀.restrict (n := d) (n' := op ⦋n⦌) (δ c))
        (fun a => X₀.restrict_mem (n := d) (n' := op ⦋n⦌) (δ c) a)
        (X₀.restrict_smul (n := d) (n' := op ⦋n⦌) (δ c))
      have hψ : (X₀.levelMap (δ c)).algHom.hom ≫ G.algHom.hom =
          (ψ.app d (𝟙 d)).hom ≫ (Y₀.levelMap (δ c)).algHom.hom := by
        have h1 : G.algHom = ψ.app (op ⦋n⦌) (δ c ≫ 𝟙 _) :=
          congrArg (fun H => H.app (op ⦋n⦌) (𝟙 _)) (hA c hc)
        have h2 : (tensorForms X₀.alg.1).map (δ c) ≫ ψ.app (op ⦋n⦌) (𝟙 d ≫ δ c) =
            ψ.app d (𝟙 d) ≫ (tensorForms Y₀.alg.1).map (δ c) := ψ.naturality (δ c) (𝟙 d)
        rw [Category.id_comp] at h2
        rw [Category.comp_id] at h1
        rw [h1]
        exact congrArg InducedCategory.Hom.hom h2
      rw [hψ] at hpre
      refine (_root_.map_sum (Y₀.restrict (δ c) j) _ _).trans
        (Eq.trans ?_ (hGd _).symm)
      refine Finset.sum_congr rfl fun a ha => (map_zsmul (Y₀.restrict (δ c) j) _ _).trans ?_
      have hgen := mapTuple_restrict_genTuple X₀ (δ c) i
      refine congrArg₂ (fun (s : ℤ) (w : ((Y₀.level (op ⦋n⦌)).obj j).carrier) => s • w) ?_ ?_
      · exact congrArg (fun e => ((before (fibre α j) a e).negOnePow : ℤ))
          (funext fun b => congrArg DGModule.Homog.degree (congrFun hgen b))
      · refine (sub_eq_zero.1 ((hpost.sub hpre).slot_boundary_eq_zero (M := X₀.levelModule d) i
          (fun l hl => sub_eq_zero.2 ((hlow l hl c hc).trans
            (congrArg (G.maps j).toFun (mapTuple_restrict_genTuple X₀ (δ c) l).symm))) ha)).trans
          (congrArg (G.maps j).toFun ((mapTuple_slot _ _ _ a _).trans ?_))
        refine congrArg₂ (fun T u => DGModule.slot T a u) hgen ?_
        refine Eq.trans ?_ (congrArg DGModule.Homog.boundary (congrFun hgen a))
        exact DGModule.Homog.ext rfl (X₀.restrict_d (δ c) a (genTuple i a).val)
    -- correct the differential by a primitive that vanishes on the horn
    have hzm : z ∈ ((Y₀.level d).obj j).deg (D - 1) := hf.prescribedBoundary_mem i
    let e := z - ((Y₀.level d).obj j).d v₀.1
    have he : ∀ c, c ≠ v → Y₀.restrict (δ c) j e = 0 := fun c hc => by
      rw [map_sub, hface c hc, Y₀.restrict_d, sub_eq_zero]
      exact congrArg _ (congrArg Subtype.val ((hv₀ c hc).trans (hxj c hc))).symm
    obtain ⟨y, hy, hy₀, hdy⟩ := (Y₀.levelModule d j).exists_kernel_primitive
      (fun c : {c // c ≠ v} => ((tensorForms Y₀.alg.1).map (δ c.1)).hom)
      (fun m a ha ha₀ hda => by
        obtain ⟨c, hc, hc₀, hdc⟩ :=
          exists_horn_primitive Y₀.alg.1 v ha (fun l hl => ha₀ ⟨l, hl⟩) hda
        exact ⟨c, hc, fun l => hc₀ l.1 l.2, hdc⟩)
      (x := e) (n := D) (sub_mem hzm (((Y₀.level d).obj j).d_mem v₀.2))
      (fun l c => congrArg (fun w : (Y₀.levelModule (op ⦋n⦌) j).basis →₀
        ((tensorForms Y₀.alg.1).obj (op ⦋n⦌)).obj.carrier => w l) (he c.1 c.2))
      ((map_sub ((Y₀.level d).obj j).d _ _).trans (by
        rw [show ((Y₀.level d).obj j).d z = 0 from hdz, ((Y₀.level d).obj j).d_d, sub_zero]; rfl))
    let y' : ((Y₀.level d).obj j).carrier := y
    refine ⟨v₀.1 + y', add_mem v₀.2 hy, fun c hc => ?_, ?_⟩
    · rw [map_add, show Y₀.restrict (δ c) j y' = 0 from Finsupp.ext fun l => hy₀ l ⟨c, hc⟩,
        add_zero]
      exact congrArg Subtype.val ((hv₀ c hc).trans (hxj c hc))
    · rw [map_add, show ((Y₀.level d).obj j).d y' = e from hdy, add_sub_cancel]
  choose g hg using key
  obtain ⟨H, hHA, hHG⟩ := exists_tupleSimplex ψ
    (⟨ψ.app d (𝟙 d), α, g⟩ : X₀.level d ⟶ Y₀.level d) rfl
  have hHmem : H ∈ (tupleMaps X₀ Y₀).obj d := by
    change (algebraPart X₀ Y₀).app d H ∈ (mapsUnderForms X₀.alg.1 Y₀.alg.1).obj d
    rw [hHA]
    exact (yonedaEquiv bb).2
  refine ⟨⟨{ l := yonedaEquiv.symm ⟨H, hHmem⟩, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine horn.hom_ext' fun c hc => yonedaEquiv.injective ?_
    rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
    refine Subtype.ext ?_
    refine (congrArg (fun w : (tupleMaps X₀ Y₀ : SSet.{u}) _⦋n + 1⦌ => E.map (δ c) w.1)
      (Equiv.apply_symm_apply SSet.yonedaEquiv
      (⟨H, hHmem⟩ : (tupleMaps X₀ Y₀ : SSet.{u}) _⦋n + 1⦌))).trans ?_
    change E.map (δ c) H = F c hc
    refine tupleSimplex_ext ?_ ?_
    · rw [NatTrans.naturality_apply (algebraPart X₀ Y₀) (δ c), hHA, hA c hc]
    · refine X₀.hom_ext_gen ?_ ?_ fun l i => ?_
      · have h := congrArg (fun K => K.app (op ⦋n⦌) (𝟙 _)) (hA c hc)
        refine Eq.trans ?_ h.symm
        exact congrArg (fun K => K.app (op ⦋n⦌) (δ c ≫ 𝟙 _)) hHA
      · refine Eq.trans ?_ (hI c hc).symm
        refine Eq.trans ?_ (congrArg ModuleTuple.Hom.indexHom hHG)
        refine Eq.trans ?_ (indexHom_restrict k H (𝟙 d) (δ c))
        exact congrArg (fun η => (H.app (op ⦋n⦌) η).indexHom)
          ((Category.comp_id (δ c)).trans (Category.id_comp (δ c)).symm)
      · have hS : ∀ S : Finset (Fin X₀.index.card), S = fibre α l →
            ∀ i : Gens (X₀.levelModule (op ⦋n⦌)) S,
              ((((SimplicialCategory.sHom X₀.forms Y₀.forms).map (δ c) H).app (op ⦋n⦌)
                (𝟙 _)).maps l).toFun (genTuple i) =
                (((F c hc).app (op ⦋n⦌) (𝟙 _)).maps l).toFun (genTuple i) := by
          rintro S rfl i
          refine (restrict_value_genTuple H (δ c) l i).symm.trans ?_
          rw [hHG]
          exact hg l i c hc
        refine hS _ (congrArg (fun a => fibre a l) ?_) i
        refine Eq.trans ?_ (congrArg ModuleTuple.Hom.indexHom hHG)
        refine Eq.trans ?_ (indexHom_restrict k H (𝟙 d) (δ c))
        exact congrArg (fun η => (H.app (op ⦋n⦌) η).indexHom)
          ((Category.comp_id (δ c)).trans (Category.id_comp (δ c)).symm)
  · refine yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg (((moduleTuplesToAlgebras k).map P Q).app (op ⦋n + 1⦌))
        (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_)
    exact Subtype.ext hHA

end DerivedGeometry
