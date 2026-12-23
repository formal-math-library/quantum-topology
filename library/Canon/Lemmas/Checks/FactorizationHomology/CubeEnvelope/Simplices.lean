/-
Simplices of little cubes with an active map.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Lifts
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Nerves

/-!
# Simplices of little cubes with an active map

A simplex of the nerve of `Pair n` is a simplex of little cubes with an active natural
transformation from its maps of pointed finite sets to a string of such maps.

## Main results

* `Checks.CubeEnvelope.ext_simplex`: the little cubes and the arrows determine the simplex.
* `Checks.CubeEnvelope.exists_simplex`: every active natural transformation comes from a simplex.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat

noncomputable section

namespace Checks.CubeEnvelope

variable {n : ℕ}

/-- An object is determined by its arrow of pointed sets. -/
theorem arrow_obj_injective : Function.Injective (arrow n).obj := by
  rintro ⟨c, s, i⟩ ⟨c', s', i'⟩ h
  obtain rfl : s = s' := congrArg (fun f : Arrow FinPtd.{1} => f.left.card) h
  obtain rfl : c = c' := congrArg (fun f : Arrow FinPtd.{1} => f.right.card) h
  have h' : (fun a => some (i a)) = fun a => some (i' a) :=
    (Arrow.mk_inj (T := FinPtd.{1}) _ _).1 h
  exact congrArg (Pair.mk c s) (funext fun a => Option.some_injective _ (congrFun h' a))

/-- The maps of pointed sets between two vertices of a simplex. -/
theorem indexAt_map {d e : SimplexCategoryᵒᵖ} (T : (SimplicialNerve (Pair n)).obj d)
    {a b : ULift.{0} (Fin (d.unop.len + 1))} (h : a ≤ b) (v : (CoherentNerve.Chains a b).obj e)
    (t : stdSimplex ℝ (Fin (e.unop.len + 1))) :
    indexAt ((T.map ⟨a⟩ ⟨b⟩).app e v) t =
      ((CoherentNerve.orderFunctor isConstantOnEdges_arrow T).map (homOfLE h)).right := by
  refine (OperadicNerve.index_simplexMap_eq_orderFunctor_map
    (EnrichedFunctor.comp SSet T (toFamilies n)) h e v t).trans ?_
  exact congrArg (OperadicNerve.Fam.Hom.index (X := Pair.family (T.obj ⟨a⟩))
      (Y := Pair.family (T.obj ⟨b⟩)))
    ((CoherentNerve.underlying_comp_map T _ _).trans (underlying_toFamilies_map _))

/-- A simplex is determined by its little cubes and its arrows of pointed finite sets. -/
theorem ext_simplex {d : SimplexCategoryᵒᵖ} {S T : (SimplicialNerve (Pair n)).obj d}
    (h₁ : (nerveToCubes n).app d S = (nerveToCubes n).app d T)
    (h₂ : (toArrows n).app d S = (toArrows n).app d T) : S = T := by
  obtain ⟨o, f, p, q⟩ := S
  obtain ⟨o', f', p', q'⟩ := T
  obtain rfl : o = o' := funext fun a =>
    arrow_obj_injective (CategoryTheory.Functor.congr_obj h₂ a.as.down)
  obtain rfl : f = f' := funext fun a => funext fun b => by
    refine hom_ext_toCubes (congrFun (congrFun (eq_of_heq
      (EnrichedFunctor.mk.inj (ULift.up_injective h₁)).2) a) b) fun e v t => ?_
    have h : a.as ≤ b.as := SimplicialThickening.Path.le (v.obj 0)
    refine (indexAt_map ⟨o, f, p, q⟩ h v t).trans
      (Eq.trans ?_ (indexAt_map ⟨o, f', p', q'⟩ h v t).symm)
    exact congrArg CommaMorphism.right (eq_of_heq (CategoryTheory.Functor.hcongr_hom h₂
      (homOfLE (ULift.down_le.2 h))))
  rfl

/-- Little cubes with an active natural transformation from their maps of pointed sets come from
a simplex. -/
theorem exists_simplex {m : ℕ}
    (S : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 1)))) (CubeFam n))
    (F : ComposableArrows FinPtd.{1} m)
    (α : CoherentNerve.toNerveApp (CubeFam.isConstantOnEdges_indexFunctor n) m S ⋙
      LittleCubesOperad.liftFinPtd ⟶ F)
    (hα : ∀ i c, α.app i c ≠ none) :
    ∃ T : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 1)))) (Pair n),
      EnrichedFunctor.comp SSet T (toCubes n) = S ∧
        CoherentNerve.toNerveApp isConstantOnEdges_arrow m T ⋙ Arrow.rightFunc = F ∧
          ∀ i, (CoherentNerve.toNerveApp isConstantOnEdges_arrow m T).obj i =
            Arrow.mk (α.app i) := by
  choose x hx using fun i c => Option.ne_none_iff_exists'.1 (hα i c)
  let X : SimplicialThickening (ULift.{0} (Fin (m + 1))) → Pair n := fun a =>
    ⟨(F.obj a.as.down).card, S.obj a, x a.as.down⟩
  let β : ∀ a b : SimplicialThickening (ULift.{0} (Fin (m + 1))),
      Fin (X a).card → Option (Fin (X b).card) := fun a b =>
    if h : a.as ≤ b.as then F.map (homOfLE (ULift.down_le.2 h)) else fun _ => none
  have hβ : ∀ (a b : SimplicialThickening (ULift.{0} (Fin (m + 1)))) (e : SimplexCategoryᵒᵖ)
      (v : (a ⟶[SSet.{0}] b).obj e) (t : stdSimplex ℝ (Fin (e.unop.len + 1)))
      (c : Fin (X a).size), ((cubesAt (X := X a) (Y := X b) ((S.map a b).app e v) t).index c).map
        (X b).index = β a b ((X a).index c) := fun a b e v t c => by
    have h : a.as ≤ b.as := SimplicialThickening.Path.le (v.obj 0)
    have h' := congrFun (α.naturality (homOfLE (ULift.down_le.2 h) : a.as.down ⟶ b.as.down)) c
    have h₁ : β a b = F.map (homOfLE (ULift.down_le.2 h)) := dif_pos h
    have h₂ : (α.app b.as.down : Fin (X b).size → _) = fun c' => some ((X b).index c') :=
      funext (hx b.as.down)
    rw [h₁]
    refine (congrArg (fun f => Option.map (X b).index (f c)) (index_chain_cubes h e v t S)).trans ?_
    refine Option.map_eq_bind.trans ((congrArg (Option.bind _) h₂.symm).trans (h'.trans ?_))
    exact congrArg (fun y => Option.bind y (F.map (homOfLE (ULift.down_le.2 h)))) (hx a.as.down c)
  choose l hl hli using fun a b => exists_comp_toCubes (β a b) (S.map a b) (hβ a b)
  have hid : ∀ a, eId SSet.{0} a ≫ l a a = eId SSet.{0} (X a) := fun a => by
    refine hom_ext_toCubes ?_ fun d e t => ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (eId SSet.{0} a ≫ ·) (hl a a)).trans ?_)
      exact (S.map_id a).trans ((toCubes n).map_id (X a)).symm
    · have h : β a a = F.map (𝟙 a.as.down) := dif_pos le_rfl
      refine (hli a a d _ t).trans ((h.trans (F.map_id _)).trans (Eq.symm ?_))
      change OperadicNerve.Fam.Hom.index
        (OperadicNerve.Fam.simplexMap (CoherentNerve.sId (X a).family d) t) = _
      rw [← CoherentNerve.constSimplex_id, OperadicNerve.Fam.simplexMap_constSimplex]
      rfl
  have hcomp : ∀ a b c, eComp SSet.{0} a b c ≫ l a c =
      (l a b ⊗ₘ l b c) ≫ eComp SSet.{0} (X a) (X b) (X c) := fun a b c => by
    refine hom_ext_toCubes ?_ fun d e t => ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (eComp SSet.{0} a b c ≫ ·) (hl a c)).trans ?_)
      refine (S.map_comp a b c).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg ((l a b ⊗ₘ l b c) ≫ ·)
        ((toCubes n).map_comp (X a) (X b) (X c))).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ eComp SSet.{0} (X a).cubes (X b).cubes (X c).cubes)
        ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (hl a b) (hl b c))).symm
    · obtain ⟨u, v⟩ := e
      have h₁ : a.as ≤ b.as := SimplicialThickening.Path.le (u.obj 0)
      have h₂ : b.as ≤ c.as := SimplicialThickening.Path.le (v.obj 0)
      refine (hli a c d _ t).trans (Eq.symm ?_)
      change OperadicNerve.Fam.Hom.index (OperadicNerve.Fam.simplexMap
        (CoherentNerve.sComp (X := (X a).family) (Y := (X b).family) (Z := (X c).family)
          ((l a b).app d u) ((l b c).app d v)) t) = _
      rw [OperadicNerve.Fam.simplexMap_sComp]
      have e₁ : β a b = F.map (homOfLE (ULift.down_le.2 h₁)) := dif_pos h₁
      have e₂ : β b c = F.map (homOfLE (ULift.down_le.2 h₂)) := dif_pos h₂
      have e₃ : β a c = F.map (homOfLE (ULift.down_le.2 h₁) ≫ homOfLE (ULift.down_le.2 h₂)) :=
        dif_pos (h₁.trans h₂)
      rw [e₃, F.map_comp, ← e₁, ← e₂, ← hli a b d u t, ← hli b c d v t]
      exact funext fun i => OperadicNerve.Fam.Hom.index_comp _ _ i
  let T : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 1)))) (Pair n) :=
    ⟨X, l, hid, hcomp⟩
  have hT : ∀ {i j : Fin (m + 1)} (f : i ⟶ j),
      ((CoherentNerve.toNerveApp isConstantOnEdges_arrow m T).map f).right = F.map f :=
    fun {i j} f => by
    have h : (ULift.up i : ULift.{0} (Fin (m + 1))) ≤ ULift.up j := ULift.up_le.2 (leOfHom f)
    have hf : β ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ = F.map f := dif_pos h
    exact (indexAt_map (d := op ⦋m⦌) T h
      (CoherentNerve.Chains.edge _ _ h (op ⦋0⦌)) default).symm.trans ((hli _ _ _ _ _).trans hf)
  refine ⟨T, EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans (hl i j),
    CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (hT f), fun i => ?_⟩
  exact congrArg Arrow.mk (funext fun c => (hx i c).symm)

end Checks.CubeEnvelope
