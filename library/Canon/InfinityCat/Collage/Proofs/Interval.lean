import Canon.InfinityCat.Collage.Proofs.ConeSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Homotopies of presheaves give homotopies of cone spaces

A homotopy of maps of simplicial presheaves on a category `E` gives a homotopy of maps of cone
spaces.  In a cone over a chain with labels in the interval, the simplex of a mapping object from
a vertex to the tip gets the label of the last vertex before the tip of each of its paths.  A
family of maps that is constant at a vertex gives a constant map of cone spaces.

## Main definitions and results

* `CoherentNerve.Collage.tensorConst M K`: the product of a presheaf with a simplicial set.
* `CoherentNerve.Collage.exists_coneHomotopy_of_presheafHomotopy`.
* `CoherentNerve.Collage.exists_coneMap_eq_const`.
-/

universe w v u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet

namespace CoherentNerve.Collage

variable {E E' : Type u} [Category.{v} E] [Category.{v} E']
  {M : Eᵒᵖ ⥤ SSet.{v}} {M' : E'ᵒᵖ ⥤ SSet.{v}}

variable (M) in
/-- The product of a simplicial presheaf with a simplicial set. -/
noncomputable def tensorConst (K : SSet.{v}) : Eᵒᵖ ⥤ SSet.{v} where
  obj a := M.obj a ⊗ K
  map f := M.map f ▷ K
  map_id a := by rw [M.map_id, id_whiskerRight]
  map_comp f g := by rw [M.map_comp, comp_whiskerRight]

section pair

variable {K : SSet.{v}}

/-- A simplex of maps with a simplex of the simplicial set, used on the maps to the tip. -/
def pairMap {X Y : Collage M} {e : SimplexCategoryᵒᵖ} (f : (homObj M X Y).obj e) (k : K.obj e) :
    (homObj (tensorConst M K) (recast X) (recast Y)).obj e :=
  match X, Y, f with
  | base _, base _, f => f
  | base _, tip, m => (m, k)
  | tip, base _, z => PEmpty.elim z
  | tip, tip, u => u

theorem pairMap_idApp (X : Collage M) (e : SimplexCategoryᵒᵖ) (k : K.obj e) :
    pairMap (idApp X e) k = idApp (recast X) e :=
  match X with
  | base _ => rfl
  | tip => rfl

theorem pairMap_map {X Y : Collage M} {e e' : SimplexCategoryᵒᵖ} (θ : e ⟶ e')
    (f : (homObj M X Y).obj e) (k : K.obj e) :
    (homObj (tensorConst M K) (recast X) (recast Y)).map θ (pairMap f k) =
      pairMap ((homObj M X Y).map θ f) (K.map θ k) :=
  match X, Y, f with
  | base _, base _, _ => rfl
  | base _, tip, _ => rfl
  | tip, base _, z => PEmpty.elim z
  | tip, tip, _ => rfl

theorem pairMap_compApp {X Y Z : Collage M} {e : SimplexCategoryᵒᵖ} (f : (homObj M X Y).obj e)
    (g : (homObj M Y Z).obj e) (k k₁ k₂ : K.obj e) (hb : IsBase Y → k = k₂)
    (ht : ¬ IsBase Y → k = k₁) :
    pairMap (compApp f g) k = compApp (pairMap f k₁) (pairMap g k₂) :=
  match X, Y, Z, f, g, hb, ht with
  | base _, base _, base _, _, _, _, _ => rfl
  | base _, base _, tip, _, _, hb, _ => by
    obtain rfl := hb trivial
    rfl
  | base _, tip, base _, _, z, _, _ => PEmpty.elim z
  | base _, tip, tip, _, _, _, ht => by
    obtain rfl := ht not_false
    rfl
  | tip, base _, _, z, _, _, _ => PEmpty.elim z
  | tip, tip, base _, _, z, _, _ => PEmpty.elim z
  | tip, tip, tip, _, _, _, _ => rfl

end pair

section path

variable {n : ℕ}

/-- The label of a path in a chain with labelled vertices before the last: the largest one. -/
noncomputable def pathValue (l : Fin (n + 1) → Fin 2)
    {i j : SimplicialThickening (ULift.{v} (Fin (n + 1 + 1)))} (p : i ⟶ j) : Fin 2 :=
  open scoped Classical in
  if ∃ k : Fin (n + 1), ULift.up k.castSucc ∈ p.I ∧ l k = 1 then 1 else 0

theorem pathValue_congr {m : ℕ} {l : Fin (n + 1) → Fin 2} {l' : Fin (m + 1) → Fin 2}
    {i j : SimplicialThickening (ULift.{v} (Fin (n + 1 + 1)))}
    {i' j' : SimplicialThickening (ULift.{v} (Fin (m + 1 + 1)))} {p : i ⟶ j} {p' : i' ⟶ j'}
    (h : (∃ k : Fin (n + 1), ULift.up k.castSucc ∈ p.I ∧ l k = 1) ↔
      ∃ k : Fin (m + 1), ULift.up k.castSucc ∈ p'.I ∧ l' k = 1) :
    pathValue l p = pathValue l' p' := by
  unfold pathValue
  classical exact if_congr h rfl rfl

/-- The simplex of the interval given by the labels of the paths of a simplex. -/
noncomputable def pathSimplex (l : Fin (n + 1) → Fin 2)
    {i j : SimplicialThickening (ULift.{v} (Fin (n + 1 + 1)))} {e : SimplexCategoryᵒᵖ}
    (s : (sHom i j).obj e) : (Δ[1] : SSet.{v}).obj e :=
  stdSimplex.objMk ⟨fun q => pathValue l (s.obj q), fun q r hqr => by
    have hsub := (s.map (homOfLE hqr)).1.1.1
    by_cases h : ∃ k : Fin (n + 1), ULift.up k.castSucc ∈ (s.obj q).I ∧ l k = 1
    · obtain ⟨k, hk, hlk⟩ := h
      show pathValue l _ ≤ pathValue l _
      rw [show pathValue l (s.obj r) = 1 from if_pos ⟨k, hsub hk, hlk⟩]
      exact Fin.le_last _
    · show pathValue l _ ≤ pathValue l _
      rw [show pathValue l (s.obj q) = 0 from if_neg h]
      exact Fin.zero_le _⟩

theorem map_pathSimplex (l : Fin (n + 1) → Fin 2)
    {i j : SimplicialThickening (ULift.{v} (Fin (n + 1 + 1)))} {e e' : SimplexCategoryᵒᵖ}
    (θ : e ⟶ e') (s : (sHom i j).obj e) :
    (Δ[1] : SSet.{v}).map θ (pathSimplex l s) = pathSimplex l ((sHom i j).map θ s) :=
  rfl

theorem pathSimplex_congr {m : ℕ} {l : Fin (n + 1) → Fin 2} {l' : Fin (m + 1) → Fin 2}
    {i j : SimplicialThickening (ULift.{v} (Fin (n + 1 + 1)))}
    {i' j' : SimplicialThickening (ULift.{v} (Fin (m + 1 + 1)))} {e : SimplexCategoryᵒᵖ}
    {s : (sHom i j).obj e} {s' : (sHom i' j').obj e}
    (h : ∀ q, pathValue l (s.obj q) = pathValue l' (s'.obj q)) :
    pathSimplex l s = pathSimplex l' s' :=
  congrArg stdSimplex.objMk (OrderHom.ext _ _ (funext h))

variable {l : Fin (n + 1) → Fin 2}

/-- Before a vertex that is not the last only the labels of the part after it count. -/
theorem pathValue_comp_of_ne_last (hl : Monotone l)
    {i j k : SimplicialThickening (ULift.{v} (Fin (n + 1 + 1)))} (p : i ⟶ j) (p' : j ⟶ k)
    (hj : j.as.down ≠ Fin.last (n + 1)) : pathValue l (p ≫ p') = pathValue l p' := by
  refine pathValue_congr ⟨?_, fun ⟨q, hq, h⟩ => ⟨q, Or.inr hq, h⟩⟩
  rintro ⟨q, hq | hq, h⟩
  · obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.2 hj
    refine ⟨j₀, ?_, ?_⟩
    · have e : ULift.up.{v} j₀.castSucc = j.as := ULift.ext _ _ hj₀
      rw [e]
      exact p'.left
    · have hle : q.castSucc ≤ j₀.castSucc := hj₀ ▸ (p.le_right _ hq)
      have := hl (Fin.castSucc_le_castSucc_iff.1 hle)
      rw [h] at this
      exact le_antisymm (Fin.le_last _) this
  · exact ⟨q, hq, h⟩

/-- After the last vertex no label counts. -/
theorem pathValue_comp_of_eq_last
    {i j k : SimplicialThickening (ULift.{v} (Fin (n + 1 + 1)))} (p : i ⟶ j) (p' : j ⟶ k)
    (hj : j.as.down = Fin.last (n + 1)) : pathValue l (p ≫ p') = pathValue l p := by
  refine pathValue_congr ⟨?_, fun ⟨q, hq, h⟩ => ⟨q, Or.inl hq, h⟩⟩
  rintro ⟨q, hq | hq, h⟩
  · exact ⟨q, hq, h⟩
  · have hle : j.as.down ≤ q.castSucc := p'.left_le _ hq
    rw [hj] at hle
    exact absurd hle (not_le.2 (Fin.castSucc_lt_last q))

end path

/-- A cone with labels in the interval, as a cone with coefficients in the product with it. -/
noncomputable def intervalFunctor {n : ℕ}
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1 + 1)))) (Collage M))
    (hS : ∀ k, IsBase (S.obj ⟨k⟩) ↔ k.down ≠ Fin.last (n + 1)) (l : Fin (n + 1) → Fin 2)
    (hl : Monotone l) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1 + 1))))
      (Collage (tensorConst M Δ[1])) where
  obj i := recast (S.obj i)
  map i j :=
    { app := fun e => ↾fun s => pairMap ((S.map i j).app e s) (pathSimplex l s)
      naturality := fun e e' θ => by
        ext s
        exact ((congrArg (pairMap · _) (NatTrans.naturality_apply (S.map i j) θ s)).trans
          (pairMap_map θ ((S.map i j).app e s) (pathSimplex l s)).symm) }
  map_id i := by
    apply (SSet.unitHomEquiv _).injective
    exact (congrArg (pairMap · _)
      ((congrArg (fun f : 𝟙_ SSet.{v} ⟶ homObj M (S.obj i) (S.obj i) =>
        SSet.unitHomEquiv _ f) (S.map_id i)).trans
          ((SSet.unitHomEquiv _).apply_symm_apply (idApp (S.obj i) _)))).trans
      ((pairMap_idApp _ _ _).trans ((SSet.unitHomEquiv _).apply_symm_apply _).symm)
  map_comp i j k := by
    refine NatTrans.ext (funext fun e => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine (congrArg (pairMap · _)
      (congrArg (fun f : (SimplicialThickening.mk i.as ⟶[SSet] SimplicialThickening.mk j.as) ⊗
          (SimplicialThickening.mk j.as ⟶[SSet] SimplicialThickening.mk k.as) ⟶
        homObj M (S.obj i) (S.obj k) => f.app e p) (S.map_comp i j k))).trans
      (pairMap_compApp _ _ _ (pathSimplex l p.1) (pathSimplex l p.2) ?_ ?_)
    · intro hb
      exact pathSimplex_congr fun q =>
        pathValue_comp_of_ne_last hl _ _ ((hS j.as).1 hb)
    · intro ht
      exact pathSimplex_congr fun q =>
        pathValue_comp_of_eq_last _ _ (not_not.1 fun h => ht ((hS j.as).2 h))

variable (M) in
/-- The cones with labels in the interval, as cones with coefficients in the product with it. -/
noncomputable def intervalMap :
    (coneSpace M : SSet.{max u v}) ⊗ (Δ[1] : SSet.{max u v}) ⟶
      coneSpace (tensorConst M Δ[1]) where
  app d := ↾fun p => ⟨⟨intervalFunctor (show EnrichedFunctor SSet.{v} (SimplicialThickening
      (ULift.{v} (Fin (d.unop.len + 1 + 1)))) (Collage M) from p.1.1.1) (isBase_iff_ne_last p.1)
      (stdSimplex.asOrderHom p.2) (stdSimplex.asOrderHom p.2).monotone,
    (eq_ofNerve_zero _).trans (congrArg ((ofNerve _).app (op ⦋0⦌))
      (congrArg nerveEquiv.symm (congrArg (fun X => recast (N := tensorConst M Δ[1]) X)
        (tip_of_vertex p.1.1))))⟩,
    fun i => (isBase_recast _).2 (p.1.2 i)⟩
  naturality d d' g := by
    ext p
    refine Subtype.ext (Subtype.ext ?_)
    refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    refine congrArg (pairMap _) (pathSimplex_congr fun q => pathValue_congr ⟨?_, ?_⟩)
    · rintro ⟨k, hk, h⟩
      refine ⟨g.unop.toOrderHom k, ?_, h⟩
      exact ⟨ULift.up k.castSucc, hk,
        ULift.ext _ _ (SSet.overVertex.extendLast_castSucc g.unop k)⟩
    · rintro ⟨k, ⟨⟨k'⟩, hk', hkk⟩, h⟩
      have e' : (SSet.overVertex.extendLast g.unop).toOrderHom k' = k.castSucc :=
        congrArg ULift.down hkk
      induction k' using Fin.lastCases with
      | last =>
        rw [SSet.overVertex.extendLast_last] at e'
        exact absurd e'.symm (Fin.castSucc_lt_last k).ne
      | cast k' =>
        rw [SSet.overVertex.extendLast_castSucc] at e'
        refine ⟨k', hk', ?_⟩
        rw [← Fin.castSucc_injective _ e'] at h
        exact h

variable (M) in
/-- The inclusion of an end in the product with the interval. -/
noncomputable def endNatTrans (c : Fin 2) : M ⟶ (𝟭 E).op ⋙ tensorConst M Δ[1] where
  app a := lift (𝟙 (M.obj a)) (SSet.const (stdSimplex.obj₀Equiv.symm c))

theorem intervalMap_end (c : Fin 2) {d : SimplexCategoryᵒᵖ}
    (σ : (coneSpace M : SSet.{max u v}).obj d) (t : (Δ[1] : SSet.{max u v}).obj d)
    (ht : ∀ i, stdSimplex.asOrderHom t i = c) :
    (intervalMap M).app d (σ, t) = (coneMap (𝟭 E) (endNatTrans M c)).app d σ := by
  refine Subtype.ext (Subtype.ext ?_)
  refine Eq.trans ?_ (coneMap_val _ _ σ).symm
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
    (Collage M) := σ.1.1
  show intervalFunctor S (isBase_iff_ne_last σ) _ (stdSimplex.asOrderHom t).monotone =
    S.comp SSet (mapFunctor (𝟭 E) (endNatTrans M c))
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  have key : ∀ {X Y : Collage M} (f : (homObj M X Y).obj e) (k : (Δ[1] : SSet.{v}).obj e)
      (_ : IsBase X → k = stdSimplex.const 1 c e),
      (⟨recast X, recast Y, pairMap f k⟩ :
          Σ A B : Collage (tensorConst M Δ[1]), (sHom A B).obj e) =
        ⟨_, _, ((mapFunctor (𝟭 E) (endNatTrans M c)).map X Y).app e f⟩ := by
    rintro (a | _) (b | _) f k hk
    · exact congrArg (fun g => (⟨base a, base b, g⟩ :
        Σ A B : Collage (tensorConst M Δ[1]), (sHom A B).obj e))
          (constSimplex_base (M := tensorConst M Δ[1]) f e).symm
    · obtain rfl := hk trivial
      rfl
    · exact PEmpty.elim f
    · rfl
  refine key ((S.map i j).app e s) _ fun hi => ?_
  obtain ⟨k₀, hk₀⟩ := Fin.exists_castSucc_eq.2 ((isBase_iff_ne_last σ i.as).1 hi)
  refine congrArg stdSimplex.objMk (OrderHom.ext _ _ (funext fun q => ?_))
  show pathValue _ (s.obj q) = c
  have hmem : ULift.up.{v} k₀.castSucc ∈ (s.obj q).I := by
    rw [show ULift.up.{v} k₀.castSucc = i.as from ULift.ext _ _ hk₀]
    exact (s.obj q).left
  unfold pathValue
  by_cases hc : c = 1
  · rw [if_pos ⟨k₀, hmem, (ht k₀).trans hc⟩, hc]
  · rw [if_neg]
    · omega
    · rintro ⟨k, -, hk⟩
      exact hc ((ht k).symm.trans hk)

section homotopy

variable (T : E ⥤ E') {H : tensorConst M Δ[1] ⟶ T.op ⋙ M'} {β₀ β₁ : M ⟶ T.op ⋙ M'}

/-- A homotopy of maps of presheaves gives a homotopy of maps of cone spaces. -/
theorem exists_coneHomotopy_of_presheafHomotopy (h₀ : ∀ a, SSet.ι₀ ≫ H.app a = β₀.app a)
    (h₁ : ∀ a, SSet.ι₁ ≫ H.app a = β₁.app a) :
    ∃ K : (coneSpace M : SSet.{max u v}) ⊗ (Δ[1] : SSet.{max u v}) ⟶ coneSpace M',
      SSet.ι₀ ≫ K = coneMap T β₀ ∧ SSet.ι₁ ≫ K = coneMap T β₁ := by
  have h : ∀ (c : Fin 2) (β : M ⟶ T.op ⋙ M'), (∀ a, (endNatTrans M c).app a ≫ H.app a = β.app a) →
      coneMap (𝟭 E) (endNatTrans M c) ≫ coneMap T H = coneMap T β := fun c β hβ =>
    coneMap_comp (M' := tensorConst M Δ[1]) (𝟭 E) (endNatTrans M c) T H T (Functor.id_comp T) β
      fun a => heq_of_eq (hβ (op a))
  refine ⟨intervalMap M ≫ coneMap T H, ?_, ?_⟩
  · ext d σ
    exact (congrArg ((coneMap T H).app d) (intervalMap_end 0 σ _ fun _ => rfl)).trans
      (congrArg (fun g : (coneSpace M : SSet.{max u v}) ⟶ coneSpace M' => g.app d σ) (h 0 β₀ h₀))
  · ext d σ
    exact (congrArg ((coneMap T H).app d) (intervalMap_end 1 σ _ fun _ => rfl)).trans
      (congrArg (fun g : (coneSpace M : SSet.{max u v}) ⟶ coneSpace M' => g.app d σ) (h 1 β₁ h₁))

end homotopy

section const

variable (T : E ⥤ E') (β : M ⟶ T.op ⋙ M') {u₀ : E'}

/-- A map to cones constant at an object and at a vertex is constant. -/
theorem exists_coneMap_eq_const (c : (M'.obj (op u₀)) _⦋0⦌) (hT : T = (Functor.const E).obj u₀)
    (hβ : ∀ a, HEq (β.app (op a)) (SSet.const c : M.obj (op a) ⟶ M'.obj (op u₀))) :
    ∃ z : (coneSpace M' : SSet.{max u v}) _⦋0⦌, coneMap T β = SSet.const z := by
  subst hT
  let g : (base u₀ : Collage M') ⟶ tip := c
  let x : ULift.{v} (Fin (0 + 1 + 1)) ⥤ Collage M' := down 1 ⋙ ComposableArrows.mk₁ g
  have hlast : x.obj (ULift.up (Fin.last 1)) = tip := rfl
  let z : (coneSpace M' : SSet.{max u v}) _⦋0⦌ := ⟨⟨ofOrderFunctor x,
    (eq_ofNerve_zero _).trans (congrArg ((ofNerve _).app (op ⦋0⦌))
      (congrArg nerveEquiv.symm hlast))⟩, fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      trivial⟩
  refine ⟨z, ?_⟩
  ext d σ
  refine Subtype.ext (Subtype.ext ((coneMap_val _ _ σ).trans ?_))
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
    (Collage M) := σ.1.1
  let r : Fin (d.unop.len + 1 + 1) →o Fin (0 + 1 + 1) :=
    (SSet.overVertex.extendLast (d.unop.const ⦋0⦌ 0)).toOrderHom
  show S.comp SSet (mapFunctor _ β) =
    (SimplicialThickening.functor r.uliftMap).comp SSet (ofOrderFunctor x)
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  have hr : ∀ k : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))),
      (IsBase (S.obj k) → r k.as.down = 0) ∧ (¬ IsBase (S.obj k) → r k.as.down = 1) := by
    rintro ⟨⟨k⟩⟩
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨k₀, rfl⟩ := Fin.exists_castSucc_eq.2 ((isBase_iff_ne_last σ ⟨k⟩).1 hk)
      exact (SSet.overVertex.extendLast_castSucc (d.unop.const ⦋0⦌ 0) k₀)
    · obtain rfl : k = Fin.last _ :=
        not_not.1 fun h => hk ((isBase_iff_ne_last σ ⟨k⟩).2 h)
      exact SSet.overVertex.extendLast_last (d.unop.const ⦋0⦌ 0)
  have key : ∀ {X Y : Collage M} (f : (homObj M X Y).obj e) (a b : Fin 2) (hab : a ≤ b)
      (_ : IsBase X → a = 0) (_ : ¬ IsBase X → a = 1) (_ : IsBase Y → b = 0)
      (_ : ¬ IsBase Y → b = 1),
      (⟨_, _, ((mapFunctor ((Functor.const E).obj u₀) β).map X Y).app e f⟩ :
          Σ A B : Collage M', (sHom A B).obj e) =
        ⟨_, _, constSimplex (x.map (homOfLE
          (show ULift.up.{v} a ≤ ULift.up b from hab))) e⟩ := by
    rintro (p | _) (q | _) f a b hab h₁ h₂ h₃ h₄
    · obtain rfl := h₁ trivial
      obtain rfl := h₃ trivial
      exact congrArg (fun g => (⟨base u₀, base u₀, g⟩ : Σ A B : Collage M', (sHom A B).obj e))
        (((constSimplex_base (M := M') (((Functor.const E).obj u₀).map f) e)).trans
          (constSimplex_base (M := M') (𝟙 u₀) e).symm)
    · obtain rfl := h₁ trivial
      obtain rfl := h₄ not_false
      refine congrArg (fun g => (⟨base u₀, tip, g⟩ : Σ A B : Collage M', (sHom A B).obj e)) ?_
      show (β.app (op p)).app e f = _
      rw [eq_of_heq (hβ p)]
      exact congrArg ((M'.obj (op u₀)).map (e.unop.const ⦋0⦌ 0).op)
        ((SSet.unitHomEquiv (M'.obj (op u₀))).apply_symm_apply c).symm
    · exact PEmpty.elim f
    · obtain rfl := h₂ not_false
      obtain rfl := h₄ not_false
      rfl
  exact key ((S.map i j).app e s) _ _ (r.monotone (ULift.down_le.2 (SimplicialThickening.Path.le (s.obj 0))))
    (hr i).1 (hr i).2 (hr j).1 (hr j).2

end const

end CoherentNerve.Collage
