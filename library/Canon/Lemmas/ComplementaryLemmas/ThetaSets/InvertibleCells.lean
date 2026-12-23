import Canon.Lemmas.ComplementaryLemmas.ThetaSets.IgnoresIsos

/-!
# Representables do not see that a cell is invertible

The free-living invertible cell `J_{k+1}` has a map to its source, the `k`-cell. Every map from
`J_{k+1}` to a representable `Θ`-set factors through it, as a shape has no invertible cells but
identities. So the source `D_k → J_{k+1}` is local for representables.
-/

open CategoryTheory Limits Opposite Simplicial

namespace ComplementaryLemmas.ThetaSets

variable {n : ℕ}

/-- The map `r` from a `Θ`-set `B` to a cell `V` of it *collapses* `B` for representables: it is a
retraction, and every map from `B` to a representable factors through it. -/
structure IsCollapse {B : (Theta n)ᵒᵖ ⥤ Type} {V : Theta n} (s : B.obj (op V))
    (r : B ⟶ yoneda.obj V) : Prop where
  retraction : r.app _ s = 𝟙 V
  factors (U : Theta n) (G : B ⟶ yoneda.obj U) (T : Theta n) (x : B.obj (op T)) :
    G.app _ x = (show T ⟶ V from r.app _ x) ≫ (show V ⟶ U from G.app _ s)

/-- The source of a collapse is local for representables. -/
theorem IsCollapse.isLocal {B : (Theta n)ᵒᵖ ⥤ Type} {V : Theta n} {s : B.obj (op V)}
    {r : B ⟶ yoneda.obj V} (h : IsCollapse s r) (U : Theta n) :
    (ObjectProperty.singleton (yoneda.obj U)).isLocal (yonedaEquiv.symm s) := by
  rintro _ ⟨⟩
  refine ⟨fun G G' e => ?_, fun f => ⟨r ≫ f, ?_⟩⟩
  · change yonedaEquiv.symm s ≫ G = yonedaEquiv.symm s ≫ G' at e
    have e' := congrArg yonedaEquiv e
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at e'
    ext T x
    exact (h.factors U G T.unop x).trans ((congrArg _ e').trans (h.factors U G' T.unop x).symm)
  · apply yonedaEquiv.injective
    change yonedaEquiv (yonedaEquiv.symm s ≫ r ≫ f) = _
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.comp_app_apply, h.retraction]
    rfl

/-- A map out of `J` is constant, if its target ignores isomorphisms. -/
theorem IgnoresIsos.app_eq {X : (Theta (n + 1))ᵒᵖ ⥤ Type} (hX : IgnoresIsos X) (G : freeIso n ⟶ X)
    {T : (Theta (n + 1))ᵒᵖ} (k k' : (freeIso n).obj T) : G.app T k = G.app T k' := by
  have h := hX ((prod.fst : freeIso n ⨯ freeIso n ⟶ _) ≫ G) T k k' k
  rwa [NatTrans.comp_app_apply, NatTrans.comp_app_apply, FunctorToTypes.prodMk_fst,
    FunctorToTypes.prodMk_fst] at h

/-- Every `Θ`-set has one map to the point. -/
theorem hom_cellZero_ext {T : Theta (n + 1)} (f g : T ⟶ Theta.cell (n + 1) 0 (Nat.zero_le _)) :
    f = g :=
  Quiver.Hom.unop_inj (toPoint_ext (n + 1) f.unop g.unop)

variable (n) in
/-- The interval collapses to its first end point. -/
theorem exists_isCollapse_freeIso :
    ∃ r : freeIso n ⟶ yoneda.obj (Theta.cell (n + 1) 0 (Nat.zero_le _)),
      IsCollapse (ComposableArrows.mk₀ (⟨false⟩ : Codiscrete Bool)) r := by
  let r : freeIso n ⟶ yoneda.obj (Theta.cell (n + 1) 0 (Nat.zero_le _)) :=
    { app T := TypeCat.ofHom fun _ => Quiver.Hom.op (toPoint (n + 1) T.unop.unop)
      naturality S T φ := by
        refine ConcreteCategory.hom_ext _ _ fun _ => ?_
        exact hom_cellZero_ext (T := T.unop) _ _ }
  refine ⟨r, hom_cellZero_ext _ _, fun U G T x => ?_⟩
  refine ((ignoresIsos_yoneda U).app_eq G x _).trans (NatTrans.naturality_apply G
    (show T ⟶ Theta.cell (n + 1) 0 (Nat.zero_le _) from r.app _ x).op
      (ComposableArrows.mk₀ (⟨false⟩ : Codiscrete Bool)))

section Suspension

variable {B : (Theta n)ᵒᵖ ⥤ Type} {V : Theta n}

/-- A cell of a `Θ`-set as a cell of the suspension. -/
def raised {T : Theta n} (b : B.obj (op T)) :
    Theta.SuspensionCell B ((Theta.suspend n).obj T) :=
  ⟨𝟙 _, fun _ _ _ => b⟩

/-- The map from the suspension of `B` to that of `V` that a map from `B` to `V` gives. -/
def suspensionLift (r : B ⟶ yoneda.obj V) :
    Theta.suspension B ⟶ yoneda.obj ((Theta.suspend n).obj V) where
  app T := TypeCat.ofHom fun x : Theta.SuspensionCell B T.unop => Quiver.Hom.op
    ⟨x.base, fun i j h => Quiver.Hom.unop (X := op (T.unop.toWreath.fiber j)) (Y := V)
      (r.app _ (x.fiber i j h))⟩
  naturality S T φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun i k h h' =>
      congrArg Quiver.Hom.unop (NatTrans.naturality_apply r _ _))

theorem restrict_raised {S T : Theta n} (ψ : S ⟶ T) (b : B.obj (op T)) :
    (raised b).restrict ((Theta.suspend n).map ψ) = raised (B.map ψ.op b) :=
  Theta.SuspensionCell.ext' (Category.comp_id _) fun _ _ _ _ => rfl

variable {s : B.obj (op V)} {r : B ⟶ yoneda.obj V} {U : Theta (n + 1)}
  (G : Theta.suspension B ⟶ yoneda.obj U)

/-- The vertices of the image of a cell of the suspension. -/
theorem base_app {T : Theta (n + 1)} (x : Theta.SuspensionCell B T) :
    (Theta.toWreathHom (show T ⟶ U from G.app (op T) x)).base =
      (Theta.toWreathHom (show (Theta.suspend n).obj V ⟶ U from
        G.app (op ((Theta.suspend n).obj V)) (raised s))).base ≫ x.base := by
  refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => ?_)))
  have hv : x.restrict (vertexMap T V v) = (raised s).restrict
      (vertexMap ((Theta.suspend n).obj V) V (x.base.unop.toOrderHom v)) :=
    Theta.SuspensionCell.ext' (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => rfl)))) fun _ j _ _ => (isEmpty_nonbase_zero.false j).elim
  have := (NatTrans.naturality_apply G (vertexMap T V v).op x).symm.trans ((congrArg _ hv).trans
    (NatTrans.naturality_apply G (vertexMap ((Theta.suspend n).obj V) V _).op (raised s)))
  exact congrArg (fun f : (chainOf V).obj ⦋0⦌ ⟶ U =>
    (Theta.toWreathHom f).base.unop.toOrderHom 0) this

theorem passes_raised {i : (SimplexCategory.intervalModBoundary.obj U.toWreath.base).obj.Nonbase}
    {k : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase}
    (hik : (SimplexCategory.intervalModBoundary.map
      (Theta.toWreathHom (show (Theta.suspend n).obj V ⟶ U from
        G.app (op ((Theta.suspend n).obj V)) (raised s))).base).hom.toFun i.1 = k.1)
    {W : Theta n} (b : B.obj (op W)) : (SimplexCategory.intervalModBoundary.map
      (Theta.toWreathHom (show (Theta.suspend n).obj W ⟶ U from
        G.app (op ((Theta.suspend n).obj W)) (raised b))).base).hom.toFun i.1 = k.1 := by
  rw [base_app G (s := s)]
  exact (congrArg (fun f => (SimplexCategory.intervalModBoundary.map f).hom.toFun i.1)
    (Category.comp_id _)).trans hik

/-- What a map out of a suspension does at one place of a shape. -/
def atPlace (i : (SimplexCategory.intervalModBoundary.obj U.toWreath.base).obj.Nonbase)
    (k : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase)
    (hik : (SimplexCategory.intervalModBoundary.map
      (Theta.toWreathHom (show (Theta.suspend n).obj V ⟶ U from
        G.app (op ((Theta.suspend n).obj V)) (raised s))).base).hom.toFun i.1 = k.1) :
    B ⟶ yoneda.obj (op (U.toWreath.fiber i)) where
  app W := TypeCat.ofHom fun b : B.obj (op W.unop) => Quiver.Hom.op
    ((Theta.toWreathHom (show (Theta.suspend n).obj W.unop ⟶ U from
      G.app (op ((Theta.suspend n).obj W.unop)) (raised b))).fiber i k (passes_raised G hik b))
  naturality S T ψ := by
    refine ConcreteCategory.hom_ext _ _ fun b => ?_
    have h : G.app (op ((Theta.suspend n).obj T.unop)) (raised (B.map ψ b)) =
        (Theta.suspend n).map ψ.unop ≫ (show (Theta.suspend n).obj S.unop ⟶ U from
          G.app (op ((Theta.suspend n).obj S.unop)) (raised b)) :=
      (congrArg _ (restrict_raised ψ.unop b).symm).trans
        (NatTrans.naturality_apply G ((Theta.suspend n).map ψ.unop).op (raised b))
    have key : ∀ {u u' : (Theta.suspend n).obj T.unop ⟶ U}, u = u' →
        ∀ i k h h', (Theta.toWreathHom u).fiber i k h = (Theta.toWreathHom u').fiber i k h' := by
      rintro _ _ rfl _ _ _ _
      rfl
    have hk : (SimplexCategory.intervalModBoundary.map
        (Theta.toWreathHom ((Theta.suspend n).map ψ.unop)).base).hom.toFun k.1 = k.1 :=
      congrArg (fun f => f.hom.toFun k.1) (SimplexCategory.intervalModBoundary.map_id _)
    exact congrArg Quiver.Hom.op ((key h i k _ (passes_comp (passes_raised G hik b) hk)).trans
      (fiber_comp _ _ (passes_raised G hik b) hk _))

/-- A map out of the suspension factors through the collapse on the cells that are raised. -/
theorem IsCollapse.app_raised (h : IsCollapse s r) {W : Theta n} (b : B.obj (op W)) :
    G.app (op ((Theta.suspend n).obj W)) (raised b) = G.app (op ((Theta.suspend n).obj W))
      (raised (B.map (Quiver.Hom.op (X := W) (Y := V) (r.app _ b)) s)) := by
  refine Quiver.Hom.unop_inj (Wreath.Hom.ext' ?_ fun i k h₁ h₂ => ?_)
  · exact (base_app G (s := s) (raised b)).trans (base_app G (s := s)
      (raised (B.map (Quiver.Hom.op (X := W) (Y := V) (r.app _ b)) s))).symm
  · have hik : (SimplexCategory.intervalModBoundary.map
        (Theta.toWreathHom (show (Theta.suspend n).obj V ⟶ U from
          G.app (op ((Theta.suspend n).obj V)) (raised s))).base).hom.toFun i.1 = k.1 :=
      passes_raised G (s := b) h₁ s
    exact congrArg Quiver.Hom.unop ((h.factors _ (atPlace G i k hik) W b).trans
      (NatTrans.naturality_apply (atPlace G i k hik)
        (Quiver.Hom.op (X := W) (Y := V) (r.app _ b)) s).symm)

theorem eq_id_of_surjective {g : ⦋1⦌ ⟶ ⦋1⦌} (hg : Function.Surjective g.toOrderHom) : g = 𝟙 _ :=
  have := SimplexCategory.epi_iff_surjective.2 hg
  SimplexCategory.eq_id_of_epi g

/-- `[1]` has one place. -/
theorem place_eq (i j : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase) :
    i = j := by
  obtain ⟨_ | ⟨g, hg⟩, hi⟩ := i <;> obtain ⟨_ | ⟨g', hg'⟩, hi'⟩ := j
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi'
  · obtain rfl := (eq_id_of_surjective hg).trans (eq_id_of_surjective hg').symm
    rfl

/-- A cell of the suspension that passes from the first vertex to the second is raised. -/
theorem exists_eq_raised {W : Theta n} (y : Theta.SuspensionCell B ((Theta.suspend n).obj W))
    {i j : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase}
    (h : (SimplexCategory.intervalModBoundary.map y.base).hom.toFun i.1 = j.1) :
    ∃ b, y = raised b := by
  have hb : y.base = 𝟙 _ := by
    obtain ⟨_ | ⟨g, hg⟩, hi⟩ := i
    · exact absurd rfl hi
    · have hs : Function.Surjective (y.base.unop ≫ g).toOrderHom := by
        by_contra hs
        exact j.2 (h.symm.trans (dif_neg hs))
      rw [eq_id_of_surjective hg, Category.comp_id] at hs
      exact Quiver.Hom.unop_inj (eq_id_of_surjective hs)
  refine ⟨y.fiber i j h, Theta.SuspensionCell.ext' hb fun i' j' h' _ => ?_⟩
  obtain rfl := place_eq i i'
  obtain rfl := place_eq j j'
  rfl

/-- Suspensions keep collapses. -/
theorem IsCollapse.suspension (h : IsCollapse s r) :
    IsCollapse (B := Theta.suspension B) (raised s) (suspensionLift r) where
  retraction := Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun i j h₁ h₂ =>
    (congrArg Quiver.Hom.unop h.retraction).trans (eqToHom_refl V.unop rfl).symm)
  factors U G T x := by
    refine hom_ext_edges (base_app G (s := s) x) fun W e => ?_
    let y : Theta.SuspensionCell B ((Theta.suspend n).obj W) := Theta.SuspensionCell.restrict e x
    let φ : (Theta.suspend n).obj W ⟶ (Theta.suspend n).obj V := (suspensionLift r).app _ y
    have key : G.app (op ((Theta.suspend n).obj W)) y =
        G.app (op ((Theta.suspend n).obj W)) ((raised s).restrict φ) := by
      by_cases hc : ∃ i j : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase,
          (SimplexCategory.intervalModBoundary.map y.base).hom.toFun i.1 = j.1
      · obtain ⟨i, j, hij⟩ := hc
        obtain ⟨b, hb⟩ := exists_eq_raised y hij
        have hφ : φ = (Theta.suspend n).map (show W ⟶ V from r.app _ b) :=
          congrArg ((suspensionLift r).app (op ((Theta.suspend n).obj W))) hb
        rw [hφ, restrict_raised, hb]
        exact h.app_raised G b
      · exact congrArg _ (Theta.SuspensionCell.ext' (Category.id_comp _).symm
          fun i j hij _ => absurd ⟨i, j, hij⟩ hc)
    let e' : (Theta.suspend n).obj W ⟶ T := e
    let t : T ⟶ (Theta.suspend n).obj V := (suspensionLift r).app (op T) x
    let g : (Theta.suspend n).obj V ⟶ U := G.app (op ((Theta.suspend n).obj V)) (raised s)
    have hφ : φ = e' ≫ t := NatTrans.naturality_apply (suspensionLift r) e.op x
    have hg : G.app (op ((Theta.suspend n).obj W)) ((raised s).restrict φ) = φ ≫ g :=
      NatTrans.naturality_apply G φ.op (raised s)
    exact (NatTrans.naturality_apply G e.op x).symm.trans (key.trans (hg.trans
      ((congrArg (· ≫ g) hφ).trans (Category.assoc e' t g))))

end Suspension

/-- The free-living invertible cell collapses to its source. -/
theorem exists_isCollapse_invertibleCell : (k n : ℕ) → (h : k ≤ n) →
    ∃ r : Theta.invertibleCell k n h ⟶ yoneda.obj (Theta.cell (n + 1) k (h.trans n.le_succ)),
      IsCollapse (Theta.invertibleCellSource k n h) r
  | 0, n, _ => exists_isCollapse_freeIso n
  | k + 1, n + 1, h =>
    let ⟨_, hr⟩ := exists_isCollapse_invertibleCell k n (Nat.le_of_succ_le_succ h)
    ⟨_, hr.suspension⟩

/-- **The source `D_k → J_{k+1}` is local for representables.** -/
theorem isLocal_invertibleCellSource (k n : ℕ) (h : k ≤ n) (U : Theta (n + 1)) :
    (ObjectProperty.singleton (yoneda.obj U)).isLocal
      (yonedaEquiv.symm (Theta.invertibleCellSource k n h)) :=
  let ⟨_, hr⟩ := exists_isCollapse_invertibleCell k n h
  hr.isLocal U

end ComplementaryLemmas.ThetaSets
