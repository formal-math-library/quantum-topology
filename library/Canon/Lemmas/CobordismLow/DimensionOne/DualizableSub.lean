import Canon.CobordismLow.DimensionOne
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.CobordismLow.ObjectPart

/-!
# The part of a symmetric monoidal Segal space on the dualizable objects

The dualizable objects of a symmetric monoidal Segal space `C` contain the unit and are closed
under the tensor product and under isomorphism. The simplices of `C⟨m⟩` all of whose vertices
have dualizable images under every morphism `⟨m⟩ ⟶ ⟨1⟩` therefore form a symmetric monoidal Segal
space, which maps to `C` fully faithfully on homotopy categories, onto the dualizable objects.

## Main results

* `CobordismLow.DualLink.isDualizable_objMap_of_segalMorphism`: an object over `⟨m⟩` with
  dualizable components has dualizable images.
* `CobordismLow.DualLink.isWeakEquivalence_homSpaceMap_of_componentInclusion`,
  `CobordismLow.DualLink.full_and_faithful_hoCatMap`: full parts are fully faithful on homotopy
  categories.
* `CobordismLow.DualLink.exists_dualizableSub`: the symmetric monoidal Segal space on the
  dualizable objects.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open NUpleSimplicialSpace

namespace CobordismLow.DualLink

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- The unit objects are dualizable. -/
theorem isDualizable_unitHom (hC : IsSymmetricMonoidal C) (t : (C.obj (0 : ℕ)).Obj) :
    IsDualizable hC (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) t) := by
  let _ := (hoSymmMonoidal hC).1
  let _ := (hoSymmMonoidal hC).2
  obtain ⟨I⟩ := hoSymmMonoidal_nonempty_comparisons hC
  have h := (nonempty_hasRightDual_congr (I.unitIso.app (hoCat.mk t))).1 ⟨hasRightDualUnit⟩
  simp only [hoCat.map_obj_mk] at h
  exact h

/-- An object over `⟨2⟩` with dualizable components has a dualizable fold. -/
theorem isDualizable_fold (hC : IsSymmetricMonoidal C) (t : (C.obj (2 : ℕ)).Obj)
    (h₀ : IsDualizable hC (objMap (C.map (SegalGamma.segalMorphism 2 0)) t))
    (h₁ : IsDualizable hC (objMap (C.map (SegalGamma.segalMorphism 2 1)) t)) :
    IsDualizable hC (objMap (C.map gammaFold) t) := by
  let _ := (hoSymmMonoidal hC).1
  let _ := (hoSymmMonoidal hC).2
  obtain ⟨I⟩ := hoSymmMonoidal_nonempty_comparisons hC
  obtain ⟨a⟩ := h₀
  obtain ⟨b⟩ := h₁
  have h := (nonempty_hasRightDual_congr (I.tensorIso.app (hoCat.mk t))).1 (by
    simp only [Functor.comp_obj, Functor.prod'_obj]
    rw [hoCat.map_obj_mk, hoCat.map_obj_mk]
    exact ⟨@hasRightDualTensor _ _ _ _ _ a b⟩)
  simp only [hoCat.map_obj_mk] at h
  exact h

/-- An object over `⟨m⟩` whose components are dualizable has a dualizable image under every
morphism to `⟨1⟩`. -/
theorem isDualizable_objMap_of_segalMorphism (hC : IsSymmetricMonoidal C) {m : ℕ}
    {t : (C.obj m).Obj}
    (ht : ∀ β : Fin m, IsDualizable hC (objMap (C.map (SegalGamma.segalMorphism m β)) t))
    (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : IsDualizable hC (objMap (C.map g) t) := by
  have key : ∀ s : Finset (Fin m), IsDualizable hC
      (objMap (C.map (SegalGamma.ofFun fun i => if i ∈ s then 1 else 0)) t) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [show SegalGamma.ofFun (m' := 1) (fun i : Fin m => if i ∈ (∅ : Finset (Fin m)) then 1
            else 0) = gammaToZero m ≫ SegalGamma.unitHom (1 : ℕ) from
          SegalGamma.hom_ext fun j => Fin.cases rfl (fun i => by simp; rfl) j, C.map_comp]
      exact isDualizable_unitHom hC _
    | @insert β s hβ ih =>
      let σ : GammaSplit (SegalGamma.segalMorphism m β)
          (SegalGamma.ofFun fun i => if i ∈ s then 1 else 0)
          (SegalGamma.ofFun fun i => if i ∈ insert β s then 1 else 0) :=
        GammaSplit.ofValues fun j => by
          refine Fin.cases (Or.inl ⟨(SegalGamma.segalMorphism m β).hom.map_point, rfl⟩)
            (fun i => ?_) j
          by_cases hi : i = β
          · subst hi
            exact Or.inr ⟨if_neg hβ, (if_pos (Finset.mem_insert_self i s)).trans
              (if_pos rfl).symm⟩
          · exact Or.inl ⟨if_neg fun h => hi (Fin.succ_injective _ (Fin.ext h)),
              if_congr (by simp [hi]) rfl rfl⟩
      have h₀ := ht β
      rw [← σ.fst_eq, C.map_comp] at h₀
      rw [← σ.snd_eq, C.map_comp] at ih
      rw [← σ.fold_eq, C.map_comp]
      exact isDualizable_fold hC _ h₀ ih
  have hg : g = SegalGamma.ofFun (fun i => if i ∈ Finset.univ.filter
      (fun i : Fin m => g.hom.toFun i.succ = 1) then 1 else 0) :=
    SegalGamma.hom_ext fun j => Fin.cases g.hom.map_point (fun i => by
      have e : ∀ x : Fin 2, x = if x = 1 then 1 else 0 := by decide
      exact (e _).trans (if_congr (by simp) rfl rfl)) j
  rw [hg]
  exact key _

/-- A component inclusion of 1-fold simplicial spaces containing every point all of whose vertices
it contains is a weak homotopy equivalence on the spaces of arrows between its objects. -/
theorem isWeakEquivalence_homSpaceMap_of_componentInclusion {X Y : NUpleSimplicialSpace.{u} 1}
    (f : X ⟶ Y) (hf : ∀ K, IsComponentInclusion (f.app K))
    (hmem : ∀ K z, (∀ v : zeroIndex 1 ⟶ K.unop, (Y.map v.op).app (op ⦋0⦌) z ∈
        Set.range ((f.app (op (zeroIndex 1))).app (op ⦋0⦌))) →
      z ∈ Set.range ((f.app K).app (op ⦋0⦌))) (a b : X.Obj) :
    IsWeakEquivalence ((homSpaceMap f a b).app (op (zeroIndex 0))) := by
  let φ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0)))
  -- a vertex of an arrow of `X` in `Y` is in `X`
  have restrict : ∀ {L K : Fin 1 → SimplexCategory} {g : L ⟶ K} {z : (Y.obj (op K)) _⦋0⦌},
      (Y.map g.op).app (op ⦋0⦌) z ∈ Set.range ((f.app (op L)).app (op ⦋0⦌)) →
      ∀ (v : zeroIndex 1 ⟶ K) (r : Fin ((L 0).len + 1)),
      (g 0).toOrderHom r = (v 0).toOrderHom 0 →
      (Y.map v.op).app (op ⦋0⦌) z ∈ Set.range ((f.app (op (zeroIndex 1))).app (op ⦋0⦌)) := by
    rintro L K g z ⟨x, hx⟩ v r hr
    let w : zeroIndex 1 ⟶ L := fun j => match j with
      | ⟨0, _⟩ => SimplexCategory.const ⦋0⦌ (L 0) r
    have hw : w ≫ g = v := by
      funext j
      match j with
      | ⟨0, _⟩ =>
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact hr
    refine ⟨(X.map w.op).app (op ⦋0⦌) x, ?_⟩
    rw [← hw, op_comp, Functor.map_comp]
    exact (congrArg (fun t => t.app (op ⦋0⦌) x) (f.naturality w.op)).trans
      (congrArg ((Y.map w.op).app (op ⦋0⦌)) hx)
  have h : ∀ (x y : (X.zeroSlice _⦋0⦌) _⦋0⦌) (x' y' : (Y.zeroSlice _⦋0⦌) _⦋0⦌)
      (_ : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') (_ : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y')
      h₁ h₂, IsWeakEquivalence (hoPullback.map (φ.app (op ⦋1⦌)) (𝟙 Δ[0])
        (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) h₁ h₂ :
          mapSpace X.zeroSlice x y ⟶ mapSpace Y.zeroSlice x' y') := by
    rintro x y _ _ rfl rfl h₁ h₂
    refine isWeakEquivalence_mapSpace_map_of_componentInclusion φ
      (hf _) (hf _) (fun e hs ht => hmem _ e fun v => ?_) x y
    rcases Fin.exists_fin_two.1 ⟨((v 0).toOrderHom 0 : Fin 2), rfl⟩ with hv | hv
    · exact restrict hs v 0 hv.symm
    · exact restrict ht v 0 hv.symm
  have e : ∀ a, (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero a) = Y.objZero (objMap f a) := fun a =>
    congrArg (fun t => t.app (op ⦋0⦌) a)
      (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)
  exact h _ _ _ _ (e a) (e b) (by ext : 1 <;> simp) (by
    ext : 1 <;> simp [SSet.const_comp] <;> exact congrArg SSet.const (e _))

/-- A map of Segal spaces that is a weak homotopy equivalence on all spaces of arrows is fully
faithful on homotopy categories. -/
theorem full_and_faithful_hoCatMap {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)
    (hX : IsSegalSpace X.zeroSlice) (hY : IsSegalSpace Y.zeroSlice)
    (h : ∀ a b : X.Obj, IsWeakEquivalence ((homSpaceMap f a b).app (op (zeroIndex 0)))) :
    (hoCat.map f).Full ∧ (hoCat.map f).Faithful := by
  refine ⟨⟨fun {p q} g => ?_⟩, ⟨fun {p q} g₁ g₂ hg => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq hY (x := objMap f a) (y := objMap f b) g
    obtain ⟨z, hz⟩ := (h a b).bijective_mapπ₀.2 (SSet.π₀.mk c)
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    exact ⟨hoCat.homMk z, (hoCat.map_map_homMk f z).trans (hoCat.homMk_congr
      (hoCat.class_eq_of_π₀_mk_eq ((SSet.mapπ₀_mk _ _).symm.trans hz)))⟩
  · obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c₁, rfl⟩ := hoCat.exists_homMk_eq hX g₁
    obtain ⟨c₂, rfl⟩ := hoCat.exists_homMk_eq hX g₂
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((h a b).bijective_mapπ₀.1 ?_))
    exact (SSet.mapπ₀_mk _ _).trans ((hoCat.π₀_mk_eq_of_homMk_eq hY
      ((hoCat.map_map_homMk f c₁).symm.trans (hg.trans (hoCat.map_map_homMk f c₂)))).trans
        (SSet.mapπ₀_mk _ _).symm)

/-- A symmetric monoidal Segal space contains one on its dualizable objects, fully faithfully on
homotopy categories. -/
theorem exists_dualizableSub (hC : IsSymmetricMonoidal C) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (ι : D ⟶ C), IsSymmetricMonoidal D ∧
      (hoCat.map (ι.app (1 : ℕ))).Full ∧ (hoCat.map (ι.app (1 : ℕ))).Faithful ∧
      (∀ d : (D.obj (1 : ℕ)).Obj, IsDualizable hC (objMap (ι.app (1 : ℕ)) d)) ∧
      ∀ x, IsDualizable hC x → ∃ d, objMap (ι.app (1 : ℕ)) d = x := by
  have kC : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K) := fun m K =>
    (hC.1 m).1.kanComplex_obj 0 K.unop
  obtain ⟨D, ι, hι, hD⟩ := exists_symmetricMonoidalPart hC kC
    (fun m => {t | ∀ g : m ⟶ (1 : ℕ), IsDualizable hC (objMap (C.map g) t)})
    (fun m x y h hx g => (nonempty_hasRightDual_hoSymmMonoidal_iff hC
      ((SSet.mapπ₀_mk _ x).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans
        (SSet.mapπ₀_mk ((C.map g).app (op (zeroIndex 1))) y)))).1 (hx g))
    (fun {m m'} g t ht g' => by
      have h := ht (g ≫ g')
      rw [C.map_comp] at h
      exact h)
    (fun m t ht g => isDualizable_objMap_of_segalMorphism hC (fun β => by
      have h := ht β (𝟙 _)
      rw [C.map_id] at h
      exact h) g)
  have mem : ∀ x : (C.obj (1 : ℕ)).Obj,
      x ∈ Set.range (((ι.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)) ↔
        ∀ g : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ), IsDualizable hC (objMap (C.map g) x) :=
    fun x => by
    refine ((hι (1 : ℕ) _).2 x).trans ⟨fun h => ?_, fun h v => ?_⟩
    · simpa [op_id] using h (𝟙 _)
    · obtain rfl : v = 𝟙 _ := hom_zeroIndex_ext _ _
      simpa [op_id] using h
  have hseg : ∀ {E : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}, IsSymmetricMonoidal E →
      IsSegalSpace (E.obj (1 : ℕ)).zeroSlice := fun hE => by
    rw [← slice_first_eq_zeroSlice]
    exact (hE.1 _).1 0 _
  have := kC (1 : ℕ)
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_hoCatMap (ι.app (1 : ℕ)) (hseg hD) (hseg hC)
    (isWeakEquivalence_homSpaceMap_of_componentInclusion _ (fun K => (hι _ K).1)
      fun K z hz => ((hι _ K).2 z).2 fun v => (mem _).1 (hz v))
  refine ⟨D, ι, hD, hfull, hfaith, fun d => ?_, fun x hx => (mem x).2 fun g => ?_⟩
  · have h := (mem _).1 ⟨d, rfl⟩ (𝟙 _)
    rw [C.map_id] at h
    exact h
  · refine isDualizable_objMap_of_segalMorphism hC (fun β => ?_) g
    rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert),
      C.map_id]
    exact hx

end CobordismLow.DualLink
