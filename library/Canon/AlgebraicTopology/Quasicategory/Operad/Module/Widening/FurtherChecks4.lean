import Canon.AlgebraicTopology.Quasicategory.Operad.Module
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action


universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet

noncomputable section

namespace OperadModuleFurtherChecks2


theorem assHom_ext_fibre {m n : ℕ} {f g : Ass.Hom m n} (h : ∀ j, f.fibre j = g.fibre j) :
    f = g := by
  refine Ass.Hom.ext ?_ (funext h)
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext o
  cases o with
  | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
  | some i =>
    cases hf : f.toFinPointed.hom.toFun (some i) with
    | none =>
      cases hg : g.toFinPointed.hom.toFun (some i) with
      | none => rfl
      | some j =>
        have := (f.mem_fibre i j).1 ((h j).symm ▸ (g.mem_fibre i j).2 hg)
        rw [hf] at this
        exact absurd this (by simp only [reduceCtorEq, not_false_eq_true])
    | some j => exact ((g.mem_fibre i j).1 (h j ▸ (f.mem_fibre i j).2 hf)).symm

theorem map_eq_flatMap_singleton {α β : Type} (g : α → β) (l : List α) :
    l.map g = l.flatMap fun a => [g a] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl

theorem ass_comp_fibre {a b c : Assoc} (f : a ⟶ b) (g : b ⟶ c) (k : Fin c) :
    (f ≫ g).fibre k = (g.fibre k).flatMap f.fibre := rfl

theorem ass_eqToHom_fibre {a b : Assoc} (h : a = b) (j : Fin b) :
    (eqToHom h).fibre j = [Fin.cast h.symm j] := by
  subst h; rfl

theorem ass_eqToHom_fibre' {a b : Assoc} (h : a = b) :
    (eqToHom h).fibre = fun j : Fin b => [Fin.cast h.symm j] :=
  funext (ass_eqToHom_fibre h)


theorem bm_toAss_eq_map {X Y : BM} (a : X ⟶ Y) : a.toAss = BM.toAss.map a := rfl

theorem bm_eqToHom_toAss {X Y : BM} (h : X = Y) :
    (eqToHom h).toAss = eqToHom (congrArg BM.toAss.obj h) := by
  subst h; rfl

theorem bm_eq {X Y : BM} (hn : X.n = Y.n) (hlo : ∀ i, X.lo i = Y.lo (Fin.cast hn i))
    (hhi : ∀ i, X.hi i = Y.hi (Fin.cast hn i)) : X = Y := by
  cases X with
  | mk n lo hi _ =>
    cases Y with
    | mk n' lo' hi' _ =>
      cases hn
      obtain rfl : lo = lo' := funext hlo
      obtain rfl : hi = hi' := funext hhi
      rfl

theorem chain_one_replicate (k : ℕ) :
    BM.chain 1 (List.replicate k ((1 : Fin 2), (1 : Fin 2))) = some 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [BM.chain, Fin.isValue, List.replicate_succ, List.foldlM_cons, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some] at ih ⊢
    exact ih

def rmLo (c : LM.Color) : Fin 2 := if c = .m then 0 else 1

theorem chain_rm (Y : LM.Color) (k : ℕ) :
    BM.chain (rmLo Y) ((((if Y = .m then [LM.Color.m] else []) ++
      List.replicate k LM.Color.a)).map fun c => (rmLo c, (1 : Fin 2))) = some 1 := by
  cases Y
  · simp only [rmLo, reduceCtorEq, ↓reduceIte, Fin.isValue, List.nil_append,
      List.map_replicate]
    exact chain_one_replicate k
  · simp only [BM.chain, rmLo, ↓reduceIte, Fin.isValue, List.cons_append, List.nil_append,
      List.map_cons, List.map_replicate, reduceCtorEq, List.foldlM_cons, Option.bind_eq_bind,
      Option.bind_some]
    simpa only [Fin.isValue, BM.chain] using chain_one_replicate k

abbrev rmIsoLM : RM ⥤ LM := RM.reverse

def lmToRM : LM ⥤ RM where
  obj y := ⟨y.n, y.col⟩
  map g := ⟨Ass.reverse.map g.toAss,
    ⟨g, Ass.Hom.ext rfl (funext fun _ => (List.reverse_reverse _).symm)⟩⟩
  map_id _ := RM.Hom.ext (Ass.reverse.map_id _)
  map_comp _ _ := RM.Hom.ext (Ass.reverse.map_comp _ _)

theorem rmIsoLM_comp_lmToRM : rmIsoLM ⋙ lmToRM = 𝟭 RM :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    change lmToRM.map (rmIsoLM.map f) = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact RM.Hom.ext (Ass.Hom.ext rfl (funext fun _ => List.reverse_reverse _))

theorem lmToRM_comp_rmIsoLM : lmToRM ⋙ rmIsoLM = 𝟭 LM :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ g => by
    change rmIsoLM.map (lmToRM.map g) = 𝟙 _ ≫ g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact LM.Hom.ext (Ass.Hom.ext rfl (funext fun _ => List.reverse_reverse _))

def rmToBM : RM ⥤ BM where
  obj x := ⟨x.n, fun i => rmLo (x.col i), fun _ => 1, fun i => by
    unfold rmLo; split_ifs <;> decide⟩
  map {x y} f := ⟨f.toAss, fun j => by
    obtain ⟨g, hg⟩ := f.reverse_mem
    obtain ⟨k, hk⟩ := g.coloring j
    rw [hg] at hk
    change (f.toAss.fibre j).reverse.map x.col = _ at hk
    have h2 : (f.toAss.fibre j).map x.col =
        (if y.col j = .m then [LM.Color.m] else []) ++ List.replicate k LM.Color.a := by
      rw [← List.reverse_reverse (f.toAss.fibre j), List.map_reverse, hk, List.reverse_append,
        List.reverse_replicate]
      split_ifs <;> rfl
    change BM.chain (rmLo (y.col j)) ((f.toAss.fibre j).map fun i => (rmLo (x.col i), 1)) =
      some 1
    have h3 : (f.toAss.fibre j).map (fun i => (rmLo (x.col i), (1 : Fin 2))) =
        ((f.toAss.fibre j).map x.col).map (fun c => (rmLo c, (1 : Fin 2))) := by
      rw [List.map_map]; rfl
    rw [h3, h2]
    exact chain_rm _ k⟩
  map_id _ := BM.Hom.ext rfl
  map_comp _ _ := BM.Hom.ext rfl

theorem rmToBM_colours :
    ((rmToBM.obj ⟨1, fun _ => .m⟩).lo ⟨0, Nat.zero_lt_one⟩,
        (rmToBM.obj ⟨1, fun _ => .m⟩).hi ⟨0, Nat.zero_lt_one⟩) = (0, 1) ∧
      ((rmToBM.obj ⟨1, fun _ => .a⟩).lo ⟨0, Nat.zero_lt_one⟩,
        (rmToBM.obj ⟨1, fun _ => .a⟩).hi ⟨0, Nat.zero_lt_one⟩) = (1, 1) :=
  ⟨rfl, rfl⟩

abbrev pt0 : Fin (LM.ofColor .m).n := ⟨0, Nat.zero_lt_one⟩

theorem prSupport_m (y : LM) :
    BM.prSupport (LM.ofColor .m) y = (List.finRange y.n).map fun j => (pt0, j) := by
  simp only [LM.ofColor, BM.prSupport, true_or, decide_true, List.filter_true]
  rw [show List.finRange 1 = [0] by decide, List.flatMap_singleton]
  rfl

theorem prSupport_m_length (y : LM) : (BM.prSupport (LM.ofColor .m) y).length = y.n := by
  rw [prSupport_m, List.length_map, List.length_finRange]

theorem pr_m_n (y : LM) : (BM.pr (LM.ofColor .m) y).n = y.n := prSupport_m_length y

theorem prSupport_m_getElem (y : LM) (k : ℕ) (hk : k < (BM.prSupport (LM.ofColor .m) y).length) :
    (BM.prSupport (LM.ofColor .m) y)[k] = (pt0, ⟨k, prSupport_m_length y ▸ hk⟩) := by
  simp only [prSupport_m, List.getElem_map, List.getElem_finRange, Fin.cast_mk]

theorem prPoint_m (y : LM) (k : Fin (BM.pr (LM.ofColor .m) y).n) :
    BM.prPoint k = (pt0, Fin.cast (pr_m_n y) k) := by
  unfold BM.prPoint
  exact List.get_eq_getElem.trans (prSupport_m_getElem y k.1 k.2)

theorem prIndex_m (y : LM) (j : Fin y.n) :
    BM.prIndex (LM.ofColor .m) y (pt0, j) = some (Fin.cast (pr_m_n y).symm j) := by
  show (BM.prSupport _ y).finIdxOf? (pt0, j) =
    some (⟨j, (prSupport_m_length y).symm ▸ j.2⟩ : Fin (BM.prSupport _ y).length)
  rw [List.finIdxOf?_eq_some_iff]
  refine ⟨?_, fun i hi h => ?_⟩
  · exact (prSupport_m_getElem y j.1 _).trans rfl
  · rw [Fin.getElem_fin, prSupport_m_getElem] at h
    have h' := congrArg (fun p => p.2.1) h
    rw [Fin.lt_def] at hi
    exact absurd h' (Nat.ne_of_lt hi)

theorem prFibre_m {y y' : LM} (g : y ⟶ y') (k : Fin (BM.pr (LM.ofColor .m) y').n) :
    BM.prFibre (𝟙 (LM.ofColor .m)) g k =
      (g.toAss.fibre (Fin.cast (pr_m_n y') k)).reverse.map (Fin.cast (pr_m_n y).symm) := by
  unfold BM.prFibre
  rw [prPoint_m]
  simp only [SProd.sprod, List.product, List.map_reverse]
  rw [show (LM.Hom.toAss (𝟙 (LM.ofColor .m))).fibre pt0 = [pt0] from rfl,
    List.flatMap_singleton]
  simp only [List.filterMap_reverse, List.filterMap_map, Function.comp_apply, List.reverse_inj]
  rw [show (fun j => BM.prIndex (LM.ofColor .m) y (pt0, j)) = some ∘ Fin.cast (pr_m_n y).symm
    from funext fun j => prIndex_m y j, List.filterMap_eq_map]

abbrev prSliceFunctor : LM ⥤ BM :=
  Functor.prod' ((Functor.const LM).obj (LM.ofColor .m)) (𝟭 LM) ⋙ BM.prFunctor

theorem rmIsoLM_comp_prSliceFunctor : rmIsoLM ⋙ prSliceFunctor = rmToBM := by
  refine CategoryTheory.Functor.ext
    (fun x => bm_eq (pr_m_n x.toLM) (fun k => ?_) (fun k => ?_)) ?_
  · change rmLo (x.col (BM.prPoint k).2) = _
    exact congrArg (fun c => rmLo (x.col c)) (congrArg Prod.snd (prPoint_m x.toLM k))
  · change (if LM.Color.m = .m then 1 else 0 : Fin 2) = 1
    rfl
  · intro x y f
    apply BM.Hom.ext
    simp only [bm_toAss_eq_map, Functor.map_comp, eqToHom_map]
    apply assHom_ext_fibre
    intro k
    rw [ass_comp_fibre, ass_comp_fibre, ass_eqToHom_fibre']
    refine (prFibre_m (rmIsoLM.map f) k).trans ?_
    change ((f.toAss.fibre _).reverse.reverse.map _) = _
    rw [List.reverse_reverse, ass_eqToHom_fibre, List.flatMap_singleton]
    exact map_eq_flatMap_singleton _ _

end OperadModuleFurtherChecks2

namespace SSet

open OperadModuleFurtherChecks2

theorem prModuleSlice_eq_nerveMap_rmToBM :
    prModuleSlice.{u} = uliftFunctor.map (nerveMap rmToBM) := by
  ext k s
  apply ULift.ext
  change _ = s.down ⋙ rmToBM
  rw [← rmIsoLM_comp_prSliceFunctor]
  rfl

end SSet
