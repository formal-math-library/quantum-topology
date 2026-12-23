import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionLeftMate

/-!
# Comparison maps read off from spans

The action of a word on an object is determined up to isomorphism by any span of cocartesian
arrows out of an object over the word.  So the comparison maps between an adjoint of a functor
over `𝒜` and the action, written with such spans, are the mates, and are invertible when the
mates are.

## Main results

* `CategoryTheory.SegalAction.exists_spanIso`: spans compute the action.
* `CategoryTheory.SegalAction.LinearHom.isIso_iff_of_spans_right`,
  `CategoryTheory.SegalAction.LinearHom.isIso_of_spans_right`: comparisons for right adjoints.
* `CategoryTheory.SegalAction.LinearHom.isIso_of_spans_left`: comparisons for left adjoints.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.SegalAction

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  (hr : IsTensored q r o T) (W : Word q o T)

/-- A span of cocartesian arrows out of an object over a word computes the action of the word. -/
theorem exists_spanIso {m y : (r ⋙ q).Fiber o} {x : 𝒳} (gA : r.obj x ≅ W.obj)
    [q.IsHomLift (𝟙 (q.obj W.obj)) gA.hom] (π : x ⟶ Fiber.fiberInclusion.obj m)
    [(r ⋙ q).IsStronglyCocartesian W.t π] (c : x ⟶ Fiber.fiberInclusion.obj y)
    [(r ⋙ q).IsStronglyCocartesian W.s c] :
    ∃ (α : x ⟶ hr.pair W m) (β : y ≅ hr.valueFiber W m),
      (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) α ∧
      r.map α ≫ (hr.wordIso W m).hom = gA.hom ∧ α ≫ hr.proj W m = π ∧
      c ≫ Fiber.fiberInclusion.map β.hom = α ≫ hr.toValue W m := by
  have hπ : (r ⋙ q).IsStronglyCocartesian (𝟙 (q.obj W.obj) ≫ W.t) π := by
    rw [id_comp]; infer_instance
  let α := hr.toPair W m (𝟙 (q.obj W.obj)) gA.hom π
  have hαA : q.IsStronglyCocartesian (𝟙 (q.obj W.obj)) (r.map α) := by
    have e : r.map α = gA.hom ≫ (hr.wordIso W m).inv := by
      rw [← hr.map_toPair W m (𝟙 (q.obj W.obj)) gA.hom π, assoc, Iso.hom_inv_id, comp_id]
    rw [e]
    exact IsStronglyCocartesian.of_isIso q _ _
  have : (r ⋙ q).IsStronglyCocartesian (𝟙 (q.obj W.obj)) α :=
    hr.isStronglyCocartesian_toPair W m _ _ hαA (by rwa [hr.toPair_proj])
  have : (r ⋙ q).IsStronglyCocartesian W.s (α ≫ hr.toValue W m) := by
    rw [← id_comp W.s]; infer_instance
  let b := IsStronglyCocartesian.map (r ⋙ q) W.s c (g := 𝟙 o) (comp_id W.s).symm
    (α ≫ hr.toValue W m)
  let b' := IsStronglyCocartesian.map (r ⋙ q) W.s (α ≫ hr.toValue W m) (g := 𝟙 o)
    (comp_id W.s).symm c
  have hy : (r ⋙ q).IsHomLift (𝟙 o) (𝟙 (Fiber.fiberInclusion.obj y)) := IsHomLift.id y.2
  have hv : (r ⋙ q).IsHomLift (𝟙 o) (𝟙 (Fiber.fiberInclusion.obj (hr.valueFiber W m))) :=
    IsHomLift.id (hr.valueFiber W m).2
  let β : y ≅ hr.valueFiber W m :=
    { hom := ⟨b, inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 o) b)⟩
      inv := ⟨b', inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 o) b')⟩
      hom_inv_id := Fiber.hom_ext (IsStronglyCocartesian.ext (r ⋙ q) W.s c (𝟙 o)
        (ψ := b ≫ b') (ψ' := 𝟙 _) (by simp [b, b']))
      inv_hom_id := Fiber.hom_ext (IsStronglyCocartesian.ext (r ⋙ q) W.s (α ≫ hr.toValue W m)
        (𝟙 o) (ψ := b' ≫ b) (ψ' := 𝟙 _) (by
          rw [← assoc]
          simp only [b, b', IsStronglyCocartesian.fac, comp_id])) }
  exact ⟨α, β, inferInstance, hr.map_toPair W m (𝟙 (q.obj W.obj)) gA.hom π,
    hr.toPair_proj W m (𝟙 (q.obj W.obj)) gA.hom π,
    IsStronglyCocartesian.fac (r ⋙ q) W.s c (comp_id W.s).symm (α ≫ hr.toValue W m)⟩

namespace LinearHom

variable (hr' : IsTensored q r' o T) (F : LinearHom q r r')
  {m y : (r ⋙ q).Fiber o} {n z : (r' ⋙ q).Fiber o} {x : 𝒳} {x' : 𝒩}
  (gA : r.obj x ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA.hom]
  (gA' : r'.obj x' ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA'.hom]
  (π : x ⟶ Fiber.fiberInclusion.obj m) [(r ⋙ q).IsStronglyCocartesian W.t π]
  (c : x ⟶ Fiber.fiberInclusion.obj y) [(r ⋙ q).IsStronglyCocartesian W.s c]
  (π' : x' ⟶ Fiber.fiberInclusion.obj n) [(r' ⋙ q).IsStronglyCocartesian W.t π']
  (c' : x' ⟶ Fiber.fiberInclusion.obj z) [(r' ⋙ q).IsStronglyCocartesian W.s c']

include gA gA' π c π' c' in
/-- The map induced on spans by an arrow out of an image is the one induced on actions. -/
theorem exists_iso_of_spans_hom (v : F.toFunctor.obj x ⟶ x')
    (hv : r'.map v ≫ gA'.hom = F.overIso.hom.app x ≫ gA.hom) (ε : F.fibreFunctor.obj m ⟶ n)
    (θ : F.fibreFunctor.obj y ⟶ z)
    (hπ : F.toFunctor.map π ≫ Fiber.fiberInclusion.map ε = v ≫ π')
    (hc : F.toFunctor.map c ≫ Fiber.fiberInclusion.map θ = v ≫ c') :
    ∃ (β : y ≅ hr.valueFiber W m) (β' : z ≅ hr'.valueFiber W n),
      θ ≫ β'.hom =
        F.fibreFunctor.map β.hom ≫ F.comp hr hr' W m ≫ valueMap hr' (𝟙 W) ε := by
  obtain ⟨α, β, hα, hαA, hαm, hβ⟩ := exists_spanIso hr W gA π c
  obtain ⟨α', β', hα', hαA', hαm', hβ'⟩ := exists_spanIso hr' W gA' π' c'
  refine ⟨β, β', ?_⟩
  have := F.map_cocartesian W.s c inferInstance
  have key : F.toFunctor.map α ≫ F.pairComp hr hr' W m ≫ pairMap hr' (𝟙 W) ε = v ≫ α' :=
    hr'.pair_hom_ext W n
      (by
        rw [← cancel_mono (hr'.wordIso W n).hom]
        simp only [r'.map_comp, assoc, map_pairMap, map_pairComp_assoc, hαA', hv]
        rw [← assoc, F.map_eq, assoc, reassoc_of% hαA]
        exact congrArg _ (comp_id _))
      (by
        rw [assoc, assoc, pairMap_proj, pairComp_proj_assoc, assoc, hαm', ← hπ]
        exact (assoc _ _ _).symm.trans (congrArg (· ≫ _)
          ((F.toFunctor.map_comp _ _).symm.trans (congrArg F.toFunctor.map hαm))))
  have : (r' ⋙ q).IsHomLift (a := F.toFunctor.obj (Fiber.fiberInclusion.obj y)) (𝟙 o)
      (Fiber.fiberInclusion.map (θ ≫ β'.hom)) := (θ ≫ β'.hom).2
  have : (r' ⋙ q).IsHomLift (a := F.toFunctor.obj (Fiber.fiberInclusion.obj y)) (𝟙 o)
      (Fiber.fiberInclusion.map
        (F.fibreFunctor.map β.hom ≫ F.comp hr hr' W m ≫ valueMap hr' (𝟙 W) ε)) :=
    (F.fibreFunctor.map β.hom ≫ F.comp hr hr' W m ≫ valueMap hr' (𝟙 W) ε).2
  refine Fiber.hom_ext (IsStronglyCocartesian.ext (r' ⋙ q) W.s (F.toFunctor.map c) (𝟙 o)
    (ψ := Fiber.fiberInclusion.map (θ ≫ β'.hom)) (ψ' := Fiber.fiberInclusion.map
      (F.fibreFunctor.map β.hom ≫ F.comp hr hr' W m ≫ valueMap hr' (𝟙 W) ε)) ?_)
  simp only [Functor.map_comp]
  refine ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans
    ((assoc _ _ _).trans (congrArg (v ≫ ·) hβ')))).trans ?_
  rw [← reassoc_of% key]
  refine Eq.symm (((assoc _ _ _).symm.trans (congrArg (· ≫ _) ((F.toFunctor.map_comp _ _).symm.trans
    (congrArg F.toFunctor.map hβ)))).trans ?_)
  refine (congrArg (· ≫ _) (F.toFunctor.map_comp _ _)).trans ((assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (((assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (F.map_toValue_comp hr hr' W m))).trans ((assoc _ _ _).trans
      (congrArg (_ ≫ ·) (toValue_valueMap hr' (𝟙 W) ε))))

include gA gA' π c π' c' in
/-- The map induced on spans by an arrow into an image is the one induced on actions. -/
theorem exists_iso_of_spans_inv (v : x' ⟶ F.toFunctor.obj x)
    (hv : r'.map v ≫ F.overIso.hom.app x ≫ gA.hom = gA'.hom) (η : n ⟶ F.fibreFunctor.obj m)
    (θ : z ⟶ F.fibreFunctor.obj y)
    (hπ : π' ≫ Fiber.fiberInclusion.map η = v ≫ F.toFunctor.map π)
    (hc : c' ≫ Fiber.fiberInclusion.map θ = v ≫ F.toFunctor.map c) :
    ∃ (β : y ≅ hr.valueFiber W m) (β' : z ≅ hr'.valueFiber W n),
      θ ≫ F.fibreFunctor.map β.hom ≫ F.comp hr hr' W m =
        β'.hom ≫ valueMap hr' (𝟙 W) η := by
  obtain ⟨α, β, hα, hαA, hαm, hβ⟩ := exists_spanIso hr W gA π c
  obtain ⟨α', β', hα', hαA', hαm', hβ'⟩ := exists_spanIso hr' W gA' π' c'
  refine ⟨β, β', ?_⟩
  have key : α' ≫ pairMap hr' (𝟙 W) η = v ≫ F.toFunctor.map α ≫ F.pairComp hr hr' W m :=
    hr'.pair_hom_ext W (F.fibreFunctor.obj m)
      (by
        rw [← cancel_mono (hr'.wordIso W (F.fibreFunctor.obj m)).hom]
        simp only [r'.map_comp, assoc, map_pairMap, map_pairComp]
        rw [← assoc (r'.map (F.toFunctor.map α)), F.map_eq, assoc, hαA, reassoc_of% hαA', hv]
        exact comp_id _)
      (by
        rw [assoc, pairMap_proj, reassoc_of% hαm', assoc, assoc, pairComp_proj, hπ]
        exact congrArg (v ≫ ·) (hαm ▸ F.toFunctor.map_comp _ _))
  refine Fiber.hom_ext (IsStronglyCocartesian.ext (r' ⋙ q) W.s c' (𝟙 o)
    (ψ := Fiber.fiberInclusion.map (θ ≫ F.fibreFunctor.map β.hom ≫ F.comp hr hr' W m))
    (ψ' := Fiber.fiberInclusion.map (β'.hom ≫ valueMap hr' (𝟙 W) η)) ?_)
  simp only [Functor.map_comp]
  rw [reassoc_of% hc, reassoc_of% hβ', toValue_valueMap, reassoc_of% key]
  refine (assoc _ _ _).trans (congrArg (v ≫ ·) ?_)
  refine (((assoc _ _ _).symm.trans (congrArg
    (fun w => w ≫ Fiber.fiberInclusion.map (F.comp hr hr' W m))
    ((F.toFunctor.map_comp _ _).symm.trans (congrArg F.toFunctor.map hβ)))).trans ?_)
  refine (congrArg (· ≫ _) (F.toFunctor.map_comp _ _)).trans ((assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (F.map_toValue_comp hr hr' W m)

omit gA gA' π c π' c' in
/-- The comparison for a right adjoint, read off from spans, is invertible exactly when
the mate is. -/
theorem isIso_iff_of_spans_right {G : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o}
    (adj : F.fibreFunctor ⊣ G)
    (gA : r.obj x ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA.hom]
    (gA' : r'.obj x' ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA'.hom]
    (π : x ⟶ Fiber.fiberInclusion.obj (G.obj n)) [(r ⋙ q).IsStronglyCocartesian W.t π]
    (c : x ⟶ Fiber.fiberInclusion.obj y) [(r ⋙ q).IsStronglyCocartesian W.s c]
    (π' : x' ⟶ Fiber.fiberInclusion.obj n) [(r' ⋙ q).IsStronglyCocartesian W.t π']
    (c' : x' ⟶ Fiber.fiberInclusion.obj z) [(r' ⋙ q).IsStronglyCocartesian W.s c']
    (v : F.toFunctor.obj x ⟶ x') (hv : r'.map v ≫ gA'.hom = F.overIso.hom.app x ≫ gA.hom)
    (θ : F.fibreFunctor.obj y ⟶ z)
    (hπ : F.toFunctor.map π ≫ Fiber.fiberInclusion.map (adj.counit.app n) = v ≫ π')
    (hc : F.toFunctor.map c ≫ Fiber.fiberInclusion.map θ = v ≫ c')
    (e : y ⟶ G.obj z) (he : F.fibreFunctor.map e ≫ adj.counit.app z = θ) :
    IsIso e ↔ IsIso (adj.homEquiv ((act hr W).obj (G.obj n)) ((act hr' W).obj n)
      ((F.compIso hr hr' W).hom.app (G.obj n) ≫ (act hr' W).map (adj.counit.app n))) := by
  obtain ⟨β₀, β₀', h⟩ :=
    F.exists_iso_of_spans_hom hr W hr' gA gA' π c π' c' v hv (adj.counit.app n) θ hπ hc
  let β : y ≅ (act hr W).obj (G.obj n) := β₀
  let β' : z ≅ (act hr' W).obj n := β₀'
  have key : e ≫ G.map β'.hom = β.hom ≫ adj.homEquiv ((act hr W).obj (G.obj n))
      ((act hr' W).obj n)
      ((F.compIso hr hr' W).hom.app (G.obj n) ≫ (act hr' W).map (adj.counit.app n)) := by
    refine (adj.homEquiv _ _).symm.injective ?_
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, adj.homEquiv_counit, he]
    exact h
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact @IsIso.of_isIso_comp_left _ _ _ _ _ β.hom _ inferInstance
      (key ▸ (inferInstance : IsIso (e ≫ G.map β'.hom)))
  · have : IsIso (e ≫ G.map β'.hom) := by rw [key]; exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right e (G.map β'.hom)

omit gA gA' π c π' c' in
/-- The comparison for a right adjoint, read off from spans, is invertible if the mate is. -/
theorem isIso_of_spans_right {G : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o}
    (adj : F.fibreFunctor ⊣ G)
    (hmate : IsIso (adj.homEquiv ((act hr W).obj (G.obj n)) ((act hr' W).obj n)
      ((F.compIso hr hr' W).hom.app (G.obj n) ≫ (act hr' W).map (adj.counit.app n))))
    (gA : r.obj x ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA.hom]
    (gA' : r'.obj x' ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA'.hom]
    (π : x ⟶ Fiber.fiberInclusion.obj (G.obj n)) [(r ⋙ q).IsStronglyCocartesian W.t π]
    (c : x ⟶ Fiber.fiberInclusion.obj y) [(r ⋙ q).IsStronglyCocartesian W.s c]
    (π' : x' ⟶ Fiber.fiberInclusion.obj n) [(r' ⋙ q).IsStronglyCocartesian W.t π']
    (c' : x' ⟶ Fiber.fiberInclusion.obj z) [(r' ⋙ q).IsStronglyCocartesian W.s c']
    (v : F.toFunctor.obj x ⟶ x') (hv : r'.map v ≫ gA'.hom = F.overIso.hom.app x ≫ gA.hom)
    (θ : F.fibreFunctor.obj y ⟶ z)
    (hπ : F.toFunctor.map π ≫ Fiber.fiberInclusion.map (adj.counit.app n) = v ≫ π')
    (hc : F.toFunctor.map c ≫ Fiber.fiberInclusion.map θ = v ≫ c')
    (e : y ⟶ G.obj z) (he : F.fibreFunctor.map e ≫ adj.counit.app z = θ) : IsIso e :=
  (F.isIso_iff_of_spans_right hr W hr' adj gA gA' π c π' c' v hv θ hπ hc e he).2 hmate

omit gA gA' π c π' c' in
/-- The comparison for a left adjoint, read off from spans, is invertible exactly when
the mate is. -/
theorem isIso_iff_of_spans_left {L : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o}
    (adj : L ⊣ F.fibreFunctor)
    (gA : r.obj x ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA.hom]
    (gA' : r'.obj x' ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA'.hom]
    (π : x ⟶ Fiber.fiberInclusion.obj (L.obj n)) [(r ⋙ q).IsStronglyCocartesian W.t π]
    (c : x ⟶ Fiber.fiberInclusion.obj y) [(r ⋙ q).IsStronglyCocartesian W.s c]
    (π' : x' ⟶ Fiber.fiberInclusion.obj n) [(r' ⋙ q).IsStronglyCocartesian W.t π']
    (c' : x' ⟶ Fiber.fiberInclusion.obj z) [(r' ⋙ q).IsStronglyCocartesian W.s c']
    (v : x' ⟶ F.toFunctor.obj x) (hv : r'.map v ≫ F.overIso.hom.app x ≫ gA.hom = gA'.hom)
    (θ : z ⟶ F.fibreFunctor.obj y)
    (hπ : π' ≫ Fiber.fiberInclusion.map (adj.unit.app n) = v ≫ F.toFunctor.map π)
    (hc : c' ≫ Fiber.fiberInclusion.map θ = v ≫ F.toFunctor.map c)
    (e : L.obj z ⟶ y) (he : adj.unit.app z ≫ F.fibreFunctor.map e = θ) :
    IsIso e ↔ IsIso ((adj.homEquiv ((act hr' W).obj n) ((act hr W).obj (L.obj n))).symm
      ((act hr' W).map (adj.unit.app n) ≫ (F.compIso hr hr' W).inv.app (L.obj n))) := by
  obtain ⟨β₀, β₀', h⟩ :=
    F.exists_iso_of_spans_inv hr W hr' gA gA' π c π' c' v hv (adj.unit.app n) θ hπ hc
  let β : y ≅ (act hr W).obj (L.obj n) := β₀
  let β' : z ≅ (act hr' W).obj n := β₀'
  have key : e ≫ β.hom = L.map β'.hom ≫
      (adj.homEquiv ((act hr' W).obj n) ((act hr W).obj (L.obj n))).symm
        ((act hr' W).map (adj.unit.app n) ≫ (F.compIso hr hr' W).inv.app (L.obj n)) := by
    refine (adj.homEquiv _ _).injective ?_
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left, Equiv.apply_symm_apply,
      adj.homEquiv_unit, he, ← cancel_mono ((F.compIso hr hr' W).hom.app (L.obj n))]
    simp only [assoc, Iso.inv_hom_id_app]
    exact h.trans (congrArg (_ ≫ ·) (comp_id _).symm)
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact @IsIso.of_isIso_comp_left _ _ _ _ _ (L.map β'.hom) _ inferInstance
      (key ▸ (inferInstance : IsIso (e ≫ β.hom)))
  · have : IsIso (e ≫ β.hom) := by rw [key]; exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right e β.hom

omit gA gA' π c π' c' in
/-- The comparison for a left adjoint, read off from spans, is invertible if the mate is. -/
theorem isIso_of_spans_left {L : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o}
    (adj : L ⊣ F.fibreFunctor)
    (hmate : IsIso ((adj.homEquiv ((act hr' W).obj n) ((act hr W).obj (L.obj n))).symm
      ((act hr' W).map (adj.unit.app n) ≫ (F.compIso hr hr' W).inv.app (L.obj n))))
    (gA : r.obj x ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA.hom]
    (gA' : r'.obj x' ≅ W.obj) [q.IsHomLift (𝟙 (q.obj W.obj)) gA'.hom]
    (π : x ⟶ Fiber.fiberInclusion.obj (L.obj n)) [(r ⋙ q).IsStronglyCocartesian W.t π]
    (c : x ⟶ Fiber.fiberInclusion.obj y) [(r ⋙ q).IsStronglyCocartesian W.s c]
    (π' : x' ⟶ Fiber.fiberInclusion.obj n) [(r' ⋙ q).IsStronglyCocartesian W.t π']
    (c' : x' ⟶ Fiber.fiberInclusion.obj z) [(r' ⋙ q).IsStronglyCocartesian W.s c']
    (v : x' ⟶ F.toFunctor.obj x) (hv : r'.map v ≫ F.overIso.hom.app x ≫ gA.hom = gA'.hom)
    (θ : z ⟶ F.fibreFunctor.obj y)
    (hπ : π' ≫ Fiber.fiberInclusion.map (adj.unit.app n) = v ≫ F.toFunctor.map π)
    (hc : c' ≫ Fiber.fiberInclusion.map θ = v ≫ F.toFunctor.map c)
    (e : L.obj z ⟶ y) (he : adj.unit.app z ≫ F.fibreFunctor.map e = θ) : IsIso e :=
  (F.isIso_iff_of_spans_left hr W hr' adj gA gA' π c π' c' v hv θ hπ hc e he).2 hmate

end LinearHom

end CategoryTheory.SegalAction
