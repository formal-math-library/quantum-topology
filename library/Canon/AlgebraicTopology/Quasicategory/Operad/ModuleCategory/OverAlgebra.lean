import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory
import Canon.AlgebraicTopology.Quasicategory.Algebra.BimoduleOperad
import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice

/-!
# Left modules over an algebra, and right modules among them

For `q : C^⊗ → BM^⊗`, with `C₋^⊗` and `C₊^⊗` the parts over the two algebra colours:

* `SSet.minusAlgebraOperad` is `Alg(C₋)^⊗` over `RM^⊗`;
* `SSet.relativeLeftModuleOperad.toMinusAlgebras` is the structure map of `LMod(C_m)^⊗` to it;
* `SSet.algebraRightModuleLift` is the map `A'` of an algebra `A` in `C₋`; it lies over `RM^⊗`
  (`algebraRightModuleLift_proj`), sends edges to transformations with inert components
  (`algebraRightModuleLift_inert`) and has the value `A` at the module colour
  (`algebraRightModuleLift_module`);
* `SSet.leftModuleOperadOver` is their fibre product `LMod_A(C_m)^⊗`, and
  `SSet.bimoduleObjectsOver` the right `B`-modules in it.

All of these are defined for every map `q`; the source takes a fibration of ∞-operads.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- A map of `Assoc^⊗` is determined by the lists of its fibres. -/
theorem Ass.Hom.ext_of_fibre {m n : ℕ} {f g : Ass.Hom m n} (h : f.fibre = g.fibre) : f = g := by
  refine Ass.Hom.ext (InducedCategory.hom_ext <| Pointed.Hom.ext <| funext ?_) h
  rintro (_ | i)
  · exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
  · refine Option.ext fun j => ?_
    have h1 := f.mem_fibre i j
    rw [h, g.mem_fibre i j] at h1
    exact h1.symm

/-- Maps of `Assoc^⊗` between equal sizes agree when their fibres list equal numbers. -/
theorem Ass.Hom.heq_of_val {m n m' n' : ℕ} {f : Ass.Hom m n} {g : Ass.Hom m' n'} (hm : m = m')
    (hn : n = n')
    (h : ∀ j, (f.fibre j).map Fin.val = (g.fibre (Fin.cast hn j)).map Fin.val) : HEq f g := by
  subst hm hn
  exact heq_of_eq (Ass.Hom.ext_of_fibre (funext fun j =>
    List.map_injective_iff.2 Fin.val_injective (h j)))

/-- Maps of `BM^⊗` between equal objects agree when their fibres list equal numbers. -/
theorem BM.Hom.heq_of_val {x y x' y' : BM} {f : x ⟶ y} {g : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : ∀ j, (f.toAss.fibre j).map Fin.val =
      (g.toAss.fibre (Fin.cast (congrArg BM.n hy) j)).map Fin.val) : HEq f g := by
  subst hx hy
  exact heq_of_eq (BM.Hom.ext (Ass.Hom.ext_of_fibre (funext fun j =>
    List.map_injective_iff.2 Fin.val_injective (h j))))

/-- Two objects of `BM^⊗` of equal sizes with equal colours at equal places are equal. -/
theorem BM.eq_of_colours {x y : BM} (h : x.n = y.n) (hlo : ∀ i, x.lo i = y.lo (Fin.cast h i))
    (hhi : ∀ i, x.hi i = y.hi (Fin.cast h i)) : x = y := by
  obtain ⟨n, lo, hi, _⟩ := x
  obtain ⟨n', lo', hi', _⟩ := y
  dsimp only at h
  subst h
  obtain rfl : lo = lo' := funext hlo
  obtain rfl : hi = hi' := funext hhi
  rfl

namespace LM

/-- Paired with a word of algebra letters, only the module letters count. -/
theorem prSupport_toLM (n : ℕ) (y : LM) :
    BM.prSupport (Ass.toLM.obj n) y = (List.finRange n) ×ˢ y.modSupport := by
  refine List.flatMap_congr fun i _ => congrArg (List.map (i, ·)) (List.filter_congr fun j _ => ?_)
  exact decide_eq_decide.2 (or_iff_right (by simp [Ass.toLM]))

/-- The pairs of a letter of `n` algebra letters and a module letter of `y`, in the order of
`finProdFinEquiv`. -/
theorem prSupport_eq_ofFn (n : ℕ) (y : LM) :
    BM.prSupport (Ass.toLM.obj n) y =
      List.ofFn fun k : Fin (n * y.modSupport.length) =>
        ((finProdFinEquiv.symm k).1, y.modSupport.get (finProdFinEquiv.symm k).2) := by
  rw [prSupport_toLM, List.ofFn_mul]
  change List.flatMap _ (List.finRange n) = _
  rw [List.flatMap_def, ← List.ofFn_id, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.2 (funext fun i => ?_)
  conv_lhs => rw [Function.comp_apply, ← List.ofFn_get y.modSupport, List.map_ofFn]
  refine List.ofFn_inj.2 (funext fun t => ?_)
  have h : finProdFinEquiv (i, t) = (⟨(i : ℕ) * y.modSupport.length + t, by
      calc (i : ℕ) * y.modSupport.length + t < (i + 1) * y.modSupport.length := by
            rw [Nat.succ_mul]; exact Nat.add_lt_add_left t.2 _
        _ ≤ _ := Nat.mul_le_mul_right _ i.2⟩ : Fin (n * y.modSupport.length)) :=
    Fin.ext (by simp [finProdFinEquiv]; ring)
  rw [← h, Equiv.symm_apply_apply]
  rfl

/-- There are `n` times as many pairs as module letters. -/
theorem length_prSupport_toLM (n : ℕ) (y : LM) :
    (BM.prSupport (Ass.toLM.obj n) y).length = n * y.modSupport.length :=
  (congrArg List.length (prSupport_eq_ofFn n y)).trans List.length_ofFn

/-- The pair at a place. -/
theorem prPoint_toLM (n : ℕ) (y : LM) (k : Fin (BM.pr (Ass.toLM.obj n) y).n) :
    BM.prPoint k = ((finProdFinEquiv.symm (Fin.cast (length_prSupport_toLM n y) k)).1,
      y.modSupport.get (finProdFinEquiv.symm (Fin.cast (length_prSupport_toLM n y) k)).2) :=
   (List.getElem_of_eq (prSupport_eq_ofFn n y) k.2).trans (List.getElem_ofFn _)

/-- The place of a pair of a letter and a module letter. -/
theorem prIndex_toLM (n : ℕ) (y : LM) (i : Fin n) (t : Fin y.modSupport.length) :
    BM.prIndex (Ass.toLM.obj n) y (i, y.modSupport.get t) =
      some (Fin.cast (length_prSupport_toLM n y).symm (finProdFinEquiv (i, t))) := by
  have hk : BM.prPoint (Fin.cast (length_prSupport_toLM n y).symm (finProdFinEquiv (i, t))) =
      (i, y.modSupport.get t) :=
    (prPoint_toLM n y _).trans <| congrArg (fun p : Fin n × Fin _ => (p.1, y.modSupport.get p.2))
      (Equiv.symm_apply_apply finProdFinEquiv (i, t))
  refine List.finIdxOf?_eq_some_iff.2 ⟨hk, fun j hj hp => ?_⟩
  have hn : (BM.prSupport (Ass.toLM.obj n) y).Nodup := by
    rw [prSupport_toLM]
    exact (List.nodup_finRange _).product (nodup_modSupport y)
  exact absurd (hn.getElem_inj_iff.1 (hp.trans hk.symm)) (Nat.ne_of_lt hj)

/-- The one module letter over a module letter is the one that `toTriv` finds. -/
theorem filter_fibre_modSupport {x y : LM} (g : x ⟶ y) (t : Fin y.modSupport.length) :
    ((LM.Hom.toAss g).fibre (y.modSupport.get t)).reverse.filter (fun j => decide (x.col j = .m)) =
      [x.modSupport.get (FinPointed.Triv.pre (LM.toTriv.map g) t)] := by
  set s := FinPointed.Triv.pre (LM.toTriv.map g) t
  have hs : toTrivFun g s = some t := FinPointed.Triv.map_pre (LM.toTriv.map g) t
  have hg : (LM.Hom.toAss g).toFinPointed.hom.toFun (some (x.modSupport.get s)) =
      some (y.modSupport.get t) := by
    rcases hq : (LM.Hom.toAss g).toFinPointed.hom.toFun (some (x.modSupport.get s)) with _ | j
    · cases (toTrivFun_none g s hq).symm.trans hs
    · rw [toTrivFun_eq g s hq, Option.some_inj] at hs
      rw [← hs, get_modIndex]
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
    ((List.nodup_reverse.2 ((LM.Hom.toAss g).nodup _)).filter _)
      (List.nodup_singleton _)).2 fun j => ?_)
  simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq, List.mem_singleton]
  refine ⟨fun h => eq_of_col g h.2 (col_get_modSupport s) (((LM.Hom.toAss g).mem_fibre _ _).1 h.1)
    hg, ?_⟩
  rintro rfl
  exact ⟨((LM.Hom.toAss g).mem_fibre _ _).2 hg, col_get_modSupport s⟩

/-- Beside an algebra letter, a letter that is not a module letter has no place. -/
theorem prIndex_toLM_eq_none (n : ℕ) (y : LM) (i : Fin n) {j : Fin y.n} (h : ¬ y.col j = .m) :
    BM.prIndex (Ass.toLM.obj n) y (i, j) = none := by
  refine List.finIdxOf?_eq_none_iff.2 fun hm => ?_
  rw [prSupport_toLM] at hm
  exact h (mem_modSupport.1 (List.mem_product.1 hm).2)

end LM

open LM in
/-- On algebra letters, `Pr` is the smash product with the module letters, in the colour `a₋`. -/
theorem BM.toLM_prod_reverse_pr :
    (Ass.toLM.prod RM.reverse) ⋙ BM.prFunctor =
      (𝟭 Assoc).prod (RM.reverse ⋙ LM.toTriv) ⋙ Ass.wedge ⋙ BM.algColour 0 := by
  have hobj (p : Assoc × RM) : (Ass.toLM.prod RM.reverse ⋙ BM.prFunctor).obj p =
      ((𝟭 Assoc).prod (RM.reverse ⋙ LM.toTriv) ⋙ Ass.wedge ⋙ BM.algColour 0).obj p :=
    BM.eq_of_colours (length_prSupport_toLM p.1 (RM.reverse.obj p.2))
      (fun k => if_pos ((congrArg (fun z : Fin (p.1 : ℕ) × Fin _ => (RM.reverse.obj p.2).col z.2)
        (prPoint_toLM p.1 (RM.reverse.obj p.2) k)).trans (col_get_modSupport _)))
      (fun k => if_neg (c := (LM.Color.a = LM.Color.m)) (t := (1 : Fin 2)) (fun h => by cases h))
  refine Functor.hext hobj fun p q f => BM.Hom.heq_of_val (hobj p) (hobj q) fun k => ?_
  change List.map Fin.val (BM.prFibre (Ass.toLM.map f.1) (RM.reverse.map f.2) k) =
    List.map Fin.val (List.map _ (f.1.fibre _))
  change List.map Fin.val (List.filterMap _ ((f.1.fibre
    (BM.prPoint (x := Ass.toLM.obj q.1) (y := RM.reverse.obj q.2) k).1) ×ˢ
    ((LM.Hom.toAss (RM.reverse.map f.2)).fibre
      (BM.prPoint (x := Ass.toLM.obj q.1) (y := RM.reverse.obj q.2) k).2).reverse)) = _
  erw [prPoint_toLM q.1 (RM.reverse.obj q.2) k]
  set t := finProdFinEquiv.symm (Fin.cast (length_prSupport_toLM q.1 (RM.reverse.obj q.2)) k)
    with ht
  change List.map Fin.val (List.filterMap _ (List.flatMap (fun i => List.map (Prod.mk i) _) _)) = _
  have hone (i : Fin (p.1 : ℕ)) :
      List.filterMap (BM.prIndex (Ass.toLM.obj p.1) (RM.reverse.obj p.2)) (List.map (Prod.mk i)
        ((LM.Hom.toAss (RM.reverse.map f.2)).fibre
          ((RM.reverse.obj q.2).modSupport.get t.2)).reverse) =
      [Fin.cast (length_prSupport_toLM p.1 (RM.reverse.obj p.2)).symm (finProdFinEquiv
        (i, FinPointed.Triv.pre (LM.toTriv.map (RM.reverse.map f.2)) t.2))] := by
    rw [List.filterMap_map]
    refine Eq.trans ?_ ((congrArg
      (List.filterMap (BM.prIndex (Ass.toLM.obj p.1) (RM.reverse.obj p.2) ∘ Prod.mk i))
      (filter_fibre_modSupport (RM.reverse.map f.2) t.2)).trans ?_)
    rotate_right
    · rw [List.filterMap_cons, Function.comp_apply, prIndex_toLM p.1]
      rfl
    · rw [List.filterMap_filter]
      refine List.filterMap_congr fun j _ => ?_
      split_ifs with h
      · rfl
      · exact prIndex_toLM_eq_none p.1 _ i (by simpa using h)
  refine (congrArg (List.map Fin.val)
    (List.filterMap_flatMap.trans (List.flatMap_congr fun i _ => hone i))).trans ?_
  exact (congrArg (List.map Fin.val) (List.map_eq_flatMap).symm).trans
    (Eq.trans List.map_map (Eq.trans (b := (f.1.fibre t.1).map (Fin.val ∘ fun i =>
      finProdFinEquiv (i, FinPointed.Triv.pre (LM.toTriv.map (RM.reverse.map f.2)) t.2)))
      (List.map_congr_left fun i _ => rfl) (Eq.symm List.map_map)))

/-- Beside the module colour, the places are the letters. -/
theorem BM.prSupport_ofColor_m (n : ℕ) :
    BM.prSupport (LM.ofColor .m) (RM.reverse.obj (Ass.toRM.obj n)) =
      List.ofFn fun j : Fin n => ((0 : Fin 1), j) := by
  refine (List.append_nil _).trans ?_
  exact (congrArg (List.map _) (List.filter_eq_self.2 fun j _ =>
    decide_eq_true (Or.inl rfl))).trans List.ofFn_eq_map.symm

/-- On the module colour and algebra letters, `Pr` is the colour `a₊`. -/
theorem BM.ofColor_m_toRM_pr :
    Functor.prod' ((Functor.const Assoc).obj (LM.ofColor .m)) (Ass.toRM ⋙ RM.reverse) ⋙
      BM.prFunctor = BM.algColour 1 := by
  have hlen (n : ℕ) :
      (BM.prSupport (LM.ofColor .m) (RM.reverse.obj (Ass.toRM.obj n))).length = n :=
    (congrArg List.length (BM.prSupport_ofColor_m n)).trans List.length_ofFn
  have hpt (n : ℕ) (k : Fin (BM.pr (LM.ofColor .m) (RM.reverse.obj (Ass.toRM.obj n))).n) :
      BM.prPoint k = ((0 : Fin 1), Fin.cast (hlen n) k) :=
    (List.getElem_of_eq (BM.prSupport_ofColor_m n) k.2).trans (List.getElem_ofFn _)
  have hobj (n : Assoc) : (Functor.prod' ((Functor.const Assoc).obj (LM.ofColor .m))
      (Ass.toRM ⋙ RM.reverse) ⋙ BM.prFunctor).obj n = (BM.algColour 1).obj n :=
    BM.eq_of_colours (hlen n) (fun k => if_neg (c := (LM.Color.a = LM.Color.m)) (t := (0 : Fin 2))
      (fun h => by cases h)) (fun k => if_pos (c := (LM.Color.m = LM.Color.m)) (t := (1 : Fin 2))
      (e := (0 : Fin 2)) rfl)
  refine Functor.hext hobj fun m n f => BM.Hom.heq_of_val (hobj m) (hobj n) fun k => ?_
  change List.map Fin.val (List.filterMap _ (([(BM.prPoint (x := LM.ofColor .m)
    (y := RM.reverse.obj (Ass.toRM.obj n)) k).1] : List (Fin 1)) ×ˢ
      ((LM.Hom.toAss (RM.reverse.map (Ass.toRM.map f))).fibre (BM.prPoint (x := LM.ofColor .m)
        (y := RM.reverse.obj (Ass.toRM.obj n)) k).2).reverse)) =
    List.map Fin.val (Ass.Hom.fibre f (Fin.cast (hlen n) k))
  erw [hpt n k]
  change List.map Fin.val (List.filterMap _
    ((List.map (Prod.mk (0 : Fin 1)) (Ass.Hom.fibre f (Fin.cast (hlen n) k)).reverse.reverse) ++
      [])) = _
  rw [List.append_nil, List.reverse_reverse]
  refine (congrArg (List.map Fin.val) (List.filterMap_map.trans (List.filterMap_congr (g := fun j =>
    some (Fin.cast (hlen m).symm j)) fun j _ => ?_))).trans ?_
  · have h := hpt m (Fin.cast (hlen m).symm j)
    refine List.finIdxOf?_eq_some_iff.2 ⟨h, fun i hi hp => ?_⟩
    have := congrArg (fun p : Fin 1 × Fin m => Fin.val p.2) ((hpt m i).symm.trans hp)
    exact absurd this (Nat.ne_of_lt hi)
  · rw [List.filterMap_eq_map', List.map_map]
    rfl

/-- Smashing with one point changes nothing. -/
theorem Ass.prod'_one_wedge :
    Functor.prod' (𝟭 Assoc) ((Functor.const Assoc).obj (show FinPointed.Triv from (1 : ℕ))) ⋙
      Ass.wedge = 𝟭 Assoc := by
  refine Functor.hext (fun n => Nat.mul_one n) fun m n f =>
    Ass.Hom.heq_of_val (Nat.mul_one m) (Nat.mul_one n) fun k => ?_
  change List.map Fin.val (List.map (fun i => finProdFinEquiv (i, _))
    (Ass.Hom.fibre f (finProdFinEquiv.symm k).1)) = _
  rw [List.map_map, show (finProdFinEquiv.symm k).1 = Fin.cast (Nat.mul_one n) k from
    Fin.ext (Nat.div_one _)]
  refine List.map_congr_left fun i _ => ?_
  exact (congrArg₂ (· + ·) (Nat.lt_one_iff.1 (Fin.isLt _)) (Nat.one_mul _)).trans (Nat.zero_add _)

end CategoryTheory

namespace SSet

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- The product functor on nerves, on algebra letters. -/
theorem assToLM_whiskerRight_prNerveMap :
    assToLM.{u} ▷ rmNerve.{u} ≫ prNerveMap =
      assNerve.{u} ◁ tauNerveMap ≫ wedgeNerveMap ≫ bmAlgColour 0 := by
  refine SSet.hom_ext fun k => ?_
  ext s
  exact congrArg ULift.up (congrArg (fun G : Assoc × RM ⥤ BM => s.1.down.prod' s.2.down ⋙ G)
    BM.toLM_prod_reverse_pr)

/-- The module colour and algebra letters lie over the colour `a₊`. -/
theorem assToRM_prModuleSlice : assToRM.{u} ≫ prModuleSlice = bmAlgColour 1 := by
  refine SSet.hom_ext fun k => ?_
  ext s
  refine congrArg ULift.up (Eq.trans ?_ (congrArg (fun G : Assoc ⥤ BM => s.down ⋙ G)
    BM.ofColor_m_toRM_pr))
  refine congrArg (fun H : Fin _ ⥤ LM × LM => H ⋙ BM.prFunctor)
    (show _ = s.down ⋙ Functor.prod' ((Functor.const Assoc).obj (LM.ofColor .m))
      (Ass.toRM ⋙ RM.reverse) from CategoryTheory.Functor.ext (fun i => rfl) fun i j g => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- An inert map of `Assoc^⊗` stays inert in `LM^⊗`. -/
theorem OverAlgebra.isInertOver_assToLM {e : assNerve.{u} _⦋1⦌} (he : IsInertOver assProj e) :
    IsInertOver lmProj (assToLM.app _ e) :=
  (LMCocartesian.isInertOver_lmProj_iff_univ _).2 he.1

/-- A map whose vertices satisfy `R` lands in the largest subcomplex with vertices in `R`. -/
theorem OverAlgebra.range_le_largestWith_zero {X Y : SSet.{u}} (f : X ⟶ Y) {R : Y _⦋0⦌ → Prop}
    (h : ∀ x, R (f.app _ x)) : Subcomplex.range f ≤ Subcomplex.largestWith Y 0 R := by
  refine le_sSup ?_
  rintro _ ⟨x, rfl⟩
  exact h x

/-- The functor of the vertex of a curried map over `x` is the map at `x`. -/
theorem OverAlgebra.mapOfVertex_curry_app {A K D : SSet.{u}} (G : A ⊗ K ⟶ D) (x : K _⦋0⦌) :
    mapOfVertex ((curry G).app _ x) = lift (𝟙 A) (const x) ≫ G := by
  rw [mapOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, lift_whiskerLeft, yonedaEquiv_symm_zero, comp_const]

/-- The functor of a restricted vertex is the restriction of the functor. -/
theorem OverAlgebra.mapOfVertex_pre_app {A A' D : SSet.{u}} (g : A' ⟶ A)
    (v : ((ihom A).obj D) _⦋0⦌) :
    mapOfVertex (((pre g).app D).app _ v) = g ≫ mapOfVertex v := by
  rw [mapOfVertex, mapOfVertex, ← yonedaEquiv_symm_comp, uncurry_pre_app, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- The functor of a vertex of `Fun_S(A, C)` lies over `S`. -/
theorem relativeFunctorSpace.toHom_over_base {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    yonedaEquiv_symm_comp, hc, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- A vertex of the largest subcomplex with vertices in `R` satisfies `R`. -/
theorem OverAlgebra.of_mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    (hx : x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

/-- An algebra in `C₋` or `C₊` sends inert edges to inert edges of `C^⊗`. -/
theorem bmSideAlgebras_inert {c : Fin 2} (A : (bmSideAlgebras q c : SSet.{u}) _⦋0⦌)
    {e : assNerve.{u} _⦋1⦌} (he : IsInertOver assProj e) :
    IsInertOver (q ≫ bmProj)
      ((relativeFunctorSpace.toHom ((bmSideAlgebras q c).ι.app _ A)).app _ e) :=
  OverAlgebra.of_mem_largestWith_zero A.2 e he

/-- The smash product of an inert map of `Assoc^⊗` with an inert map is inert. -/
theorem OverAlgebra.isInertOver_wedgeNerveMap {e : assNerve.{u} _⦋1⦌} (he : IsInertOver assProj e)
    (g : trivNerve.{u} _⦋1⦌) : IsInertOver assProj (wedgeNerveMap.app _ (e, g)) := by
  suffices h : FinPointed.inert (assProj.app _ (wedgeNerveMap.app _ (e, g))).down.hom from
    ⟨h, AssCocartesian.isCocartesianEdge_assProj _ h⟩
  obtain ⟨e⟩ := e
  obtain ⟨g⟩ := g
  obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨a, b, β, rfl⟩ := ComposableArrows.mk₁_surjective g
  change FinPointed.inert (Ass.wedge.map ((α, β) : (m, a) ⟶ (n, b))).toFinPointed
  have hα : FinPointed.inert α.toFinPointed := he.1
  intro l
  obtain ⟨⟨k, k'⟩, rfl⟩ := finProdFinEquiv.surjective l
  obtain ⟨_ | i, hi, hu⟩ := hα k
  · cases α.toFinPointed.hom.map_point.symm.trans hi
  set f := Ass.wedge.map ((α, β) : (m, a) ⟶ (n, b))
  have hfib : f.fibre (finProdFinEquiv (k, k')) =
      (α.fibre k).map fun i => finProdFinEquiv (i, FinPointed.Triv.pre β k') := by
    change List.map _ _ = _
    simp only [Equiv.symm_apply_apply]
  refine ⟨some (finProdFinEquiv (i, FinPointed.Triv.pre β k')), ?_, ?_⟩
  · refine (f.mem_fibre _ _).1 ?_
    rw [hfib]
    exact List.mem_map.2 ⟨i, (α.mem_fibre _ _).2 hi, rfl⟩
  · rintro (_ | x) hx
    · cases f.toFinPointed.hom.map_point.symm.trans hx
    · have hx' := (f.mem_fibre _ _).2 hx
      rw [hfib] at hx'
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hx'
      rw [Option.some_injective _ (hu (some a') ((α.mem_fibre _ _).1 ha'))]

/-! ### Algebras in `C₋` and the map `A'` -/

/-- The bifunctor `Assoc^⊗ × RM^⊗ → Assoc^⊗ ⊆ BM^⊗`: the module letters, the smash product and
the colour `a₋`. -/
abbrev minusBifunctor : assNerve.{u} ⊗ rmNerve.{u} ⟶ bmNerve.{u} :=
  assNerve.{u} ◁ tauNerveMap ≫ wedgeNerveMap ≫ bmAlgColour 0

/-- `Alg(C₋)^⊗`: a map `K → Alg(C₋)^⊗` over `RM^⊗` is a map `Assoc^⊗ × K → C^⊗` over `BM^⊗`,
through `minusBifunctor`, whose restriction to each vertex of `K` sends inert edges to inert
edges. -/
abbrev minusAlgebraOperad : (relativeAlgebraFamily minusBifunctor q).Subcomplex :=
  relativeAlgebraOperad minusBifunctor q assProj bmProj

/-- A map whose vertices name inert-preserving functors lands in `Alg(C₋)^⊗`. -/
theorem range_le_minusAlgebraOperad {K : SSet.{u}} (f : K ⟶ relativeAlgebraFamily minusBifunctor q)
    (h : ∀ x e, IsInertOver assProj e → IsInertOver (q ≫ bmProj)
      ((mapOfVertex ((f ≫ pullback.fst _ _).app _ x)).app _ e)) :
    Subcomplex.range f ≤ minusAlgebraOperad q :=
  OverAlgebra.range_le_largestWith_zero f h

/-- The structure map `LMod(C_m)^⊗ → Alg(C₋)^⊗`: restriction to the algebra letters. -/
def relativeLeftModuleOperad.toMinusAlgebras :
    (relativeLeftModuleOperad q : SSet.{u}) ⟶ minusAlgebraOperad q :=
  Subcomplex.lift (pullback.lift ((relativeLeftModuleOperad q).ι ≫ pullback.fst _ _ ≫
      (pre assToLM).app C) (relativeLeftModuleOperad.proj q) (by
    rw [Category.assoc, Category.assoc, ← (pre assToLM).naturality q,
      ← Category.assoc (pullback.fst _ _), pullback.condition, relativeLeftModuleOperad.proj,
      Category.assoc, Category.assoc, curry_pre_app, assToLM_whiskerRight_prNerveMap]))
    (range_le_minusAlgebraOperad q _ fun v e he => by
      rw [pullback.lift_fst]
      change IsInertOver _ ((mapOfVertex (((pre assToLM).app C).app _
        ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _ v.1))).app _ e)
      rw [OverAlgebra.mapOfVertex_pre_app]
      exact OverAlgebra.of_mem_largestWith_zero v.2 _ (OverAlgebra.isInertOver_assToLM he))

/-- The map `A' : RM^⊗ → Alg(C₋)^⊗` of an algebra `A` in `C₋`: it corresponds to
`id × τ`, then `∧'`, then `A`. -/
def algebraRightModuleLift (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    rmNerve.{u} ⟶ minusAlgebraOperad q :=
  Subcomplex.lift (pullback.lift (curry (assNerve.{u} ◁ tauNerveMap ≫ wedgeNerveMap ≫
      relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A))) (𝟙 _) (by
    rw [← curry_natural_right, Category.assoc, Category.assoc, Category.id_comp,
      relativeFunctorSpace.toHom_over_base]))
    (range_le_minusAlgebraOperad q _ fun X e he => by
      rw [pullback.lift_fst, OverAlgebra.mapOfVertex_curry_app]
      exact bmSideAlgebras_inert q A (OverAlgebra.isInertOver_wedgeNerveMap he _))

/-- The functor of `A'(X)` is `A` after `∧'` at the module letters of `X`. -/
theorem algebraRightModuleLift_comp_fst (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    algebraRightModuleLift q A ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _ =
      curry (assNerve.{u} ◁ tauNerveMap ≫ wedgeNerveMap ≫
        relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A)) := by
  rw [algebraRightModuleLift, Subcomplex.lift_ι_assoc, pullback.lift_fst]

/-- `A'` lies over `RM^⊗`. -/
theorem algebraRightModuleLift_proj (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    algebraRightModuleLift q A ≫ relativeAlgebraOperad.proj minusBifunctor q assProj bmProj =
      𝟙 _ := by
  rw [relativeAlgebraOperad.proj, algebraRightModuleLift, Subcomplex.lift_ι_assoc,
    pullback.lift_snd]

/-- `A'` sends every edge, so every inert one, to a transformation with inert components
(`τ` takes every edge to an inert map). -/
theorem algebraRightModuleLift_inert (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (e : rmNerve.{u} _⦋1⦌) :
    IsInertNatTrans (q ≫ bmProj) (uncurry (yonedaEquiv.symm
      ((algebraRightModuleLift q A ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _).app _ e))) := by
  intro k
  rw [algebraRightModuleLift_comp_fst, natTransComponent, ← yonedaEquiv_symm_comp,
    uncurry_natural_left, uncurry_curry]
  rw [← Category.assoc (assNerve.{u} ◁ _), ← MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc, lift_whiskerLeft, ← Category.assoc, yonedaEquiv_comp]
  refine bmSideAlgebras_inert q A ?_
  rw [yonedaEquiv_comp]
  refine OverAlgebra.isInertOver_wedgeNerveMap (e := _) ?_ _
  suffices h : FinPointed.inert (assProj.app _ ((const (X := (Δ[1] : SSet.{u})) k).app _
      (stdSimplex.objEquiv.symm (𝟙 _)))).down.hom from
    ⟨h, AssCocartesian.isCocartesianEdge_assProj _ h⟩
  obtain ⟨k⟩ := k
  obtain ⟨n, rfl⟩ := ComposableArrows.mk₀_surjective k
  exact FinPointed.Triv.inert_id _

/-- `A'` lifts `A`: at the module colour its value is `A`. -/
theorem algebraRightModuleLift_module (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    mapOfVertex ((algebraRightModuleLift q A ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _).app _
      (rmVertex ⟨1, fun _ => .m⟩)) =
        relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A) := by
  rw [algebraRightModuleLift_comp_fst, OverAlgebra.mapOfVertex_curry_app]
  rw [← Category.assoc, lift_whiskerLeft, const_comp, ← Category.assoc,
    show lift (𝟙 assNerve.{u}) (const (tauNerveMap.app _ (rmVertex ⟨1, fun _ => .m⟩))) ≫
      wedgeNerveMap = 𝟙 _ from ?_, Category.id_comp]
  refine SSet.hom_ext fun k => ?_
  ext s
  refine congrArg ULift.up (Eq.trans ?_ ((congrArg (fun G : Assoc ⥤ Assoc => s.down ⋙ G)
    Ass.prod'_one_wedge).trans (Functor.comp_id s.down)))
  refine Eq.trans ?_ (Functor.assoc _ _ _)
  refine congrArg (fun H : Fin _ ⥤ Assoc × FinPointed.Triv => H ⋙ Ass.wedge) ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j g => ?_
  exact Eq.trans (b := (s.down ⋙ Functor.prod' (𝟭 Assoc) ((Functor.const Assoc).obj
      (show FinPointed.Triv from (1 : ℕ)))).map g)
    (Prod.ext rfl ((RM.reverse ⋙ LM.toTriv).map_id (RM.mk 1 fun _ => LM.Color.m)))
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `LMod_A(C_m)^⊗`: the fibre product of `LMod(C_m)^⊗` and `RM^⊗` over `Alg(C₋)^⊗`, by the
structure map and `A'`. It is defined for every map `q`.

See more: lurie-ha p.551 -/
abbrev leftModuleOperadOver (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (relativeLeftModuleOperad.toMinusAlgebras q) (algebraRightModuleLift q A)

variable (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)

/-- The projection of `LMod_A(C_m)^⊗` to `RM^⊗`. -/
def leftModuleOperadOver.proj : leftModuleOperadOver q A ⟶ rmNerve.{u} :=
  pullback.snd _ _

/-- The left module of an object of `LMod_A(C_m)^⊗`, with its algebra no longer fixed. -/
def leftModuleOperadOver.toLeftModule :
    leftModuleOperadOver q A ⟶ relativeLeftModuleOperad q :=
  pullback.fst _ _

/-- The module underlying a left module. -/
def leftModuleOperadOver.toModule : leftModuleOperadOver q A ⟶ C :=
  leftModuleOperadOver.toLeftModule q A ≫ relativeLeftModuleOperad.forget q ≫ pullback.fst _ _

/-- An object over `X` comes from a left module over `X`. -/
theorem leftModuleOperadOver.fst_proj :
    leftModuleOperadOver.toLeftModule q A ≫ relativeLeftModuleOperad.proj q =
      leftModuleOperadOver.proj q A := by
  have := congrArg (fun φ => φ ≫ relativeAlgebraOperad.proj minusBifunctor q assProj bmProj)
    (pullback.condition (f := relativeLeftModuleOperad.toMinusAlgebras q)
      (g := algebraRightModuleLift q A))
  simp only [Category.assoc, algebraRightModuleLift_proj, Category.comp_id] at this
  rwa [relativeLeftModuleOperad.toMinusAlgebras, relativeAlgebraOperad.proj,
    Subcomplex.lift_ι_assoc, pullback.lift_snd] at this

/-- The module underlying an object over `X` lies over `Pr(m, X)`. -/
theorem leftModuleOperadOver.toModule_comp :
    leftModuleOperadOver.toModule q A ≫ q = leftModuleOperadOver.proj q A ≫ prModuleSlice := by
  rw [leftModuleOperadOver.toModule, Category.assoc, Category.assoc, pullback.condition,
    ← leftModuleOperadOver.fst_proj q A, ← relativeLeftModuleOperad.forget_snd]
  simp only [Category.assoc]

/-- The restriction `RMod(LMod_A(C_m)) → Alg(C₊)`, along `{m} × Assoc^⊗ ⊆ LM^⊗ × RM^⊗`. -/
def bimoduleAlgebraRestriction :
    (rightModuleObjects (leftModuleOperadOver.proj q A) : SSet.{u}) ⟶
      relativeFunctorSpace (bmAlgColour 1) q :=
  pullback.lift ((rightModuleObjects _).ι ≫ pullback.fst _ _ ≫ (pre assToRM).app _ ≫
      (ihom assNerve.{u}).map (leftModuleOperadOver.toModule q A))
    ((rightModuleObjects _).ι ≫ pullback.snd _ _) (by
    simp only [Category.assoc, ← Functor.map_comp, leftModuleOperadOver.toModule_comp]
    rw [Functor.map_comp, ← (pre assToRM).naturality_assoc (leftModuleOperadOver.proj q A),
      ← Category.assoc (pullback.fst _ _), pullback.condition]
    have h : (((pre assToRM.{u}).app rmNerve.{u} ≫ (ihom assNerve.{u}).map prModuleSlice).app _
        (yonedaEquiv (curry (fst rmNerve.{u} Δ[0] ≫ 𝟙 _)))) =
          yonedaEquiv (curry (fst assNerve.{u} Δ[0] ≫ bmAlgColour 1)) := by
      rw [← yonedaEquiv_comp, curry_pre_app_assoc, ← curry_natural_right]
      simp only [Category.comp_id, whiskerRight_fst_assoc,
        assToRM_prModuleSlice, Category.assoc]
    exact congrArg ((rightModuleObjects _).ι ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (pullback.snd _ _ ≫ ·) ((const_comp _ _).trans (congrArg const h)))))

/-- The functor of a restricted right module: its underlying modules at the algebra letters. -/
theorem bimoduleAlgebraRestriction_fst :
    bimoduleAlgebraRestriction q A ≫ pullback.fst _ _ =
      (rightModuleObjects (leftModuleOperadOver.proj q A)).ι ≫ pullback.fst _ _ ≫
        (pre assToRM.{u}).app (leftModuleOperadOver q A) ≫
          (ihom assNerve.{u}).map (leftModuleOperadOver.toModule q A) :=
  pullback.lift_fst _ _ _

/-- `RMod_B(LMod_A(C_m))`: the fibre of the restriction over the algebra `B` in `C₊`. It is
defined for every map `q`.

See more: lurie-ha p.551 -/
abbrev bimoduleObjectsOver (B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber (bimoduleAlgebraRestriction q A) ((bmSideAlgebras q 1).ι.app _ B)

end SSet
